/-
The complexes of diagrams in a based manifold, read in those of pairs of handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.ReadVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairMaps

/-!
# Floer complexes in the complexes of pairs

A diagram in a based manifold, whose surface is read on a based surface, has a pair of handlebodies
there.  The pair has a transitive system of complexes over the surface of any other diagram that is
read on the based surface.  The Floer complex of the first diagram is a part of them.  Naturality
maps on one surface are the identity on this part, and diffeomorphisms of the based surface change
the reading.

## Main definition

* `FurtherProofs.FloerNaturality.IsDiagramPair.hom`: the complex of a vertex in that of its pair.

## Main results

* `FurtherProofs.FloerNaturality.IsDiagramPair.hom_eq`: it is given by each reading.
* `FurtherProofs.FloerNaturality.IsDiagramPair.mono_hom`: it is a monomorphism.
* `FurtherProofs.FloerNaturality.IsDiagramPair.surface_comp_hom`: naturality maps on one surface.
* `FurtherProofs.FloerNaturality.IsDiagramPair.hom_comp_pairMap`: diffeomorphisms.
* `FurtherProofs.FloerNaturality.IsDiagramPair.push_comp_hom`: vertices that are carried along.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {F : BasedSurface}
  {E : PointedDiagram} {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}
  {n : FloerVertex X f s} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : BodyPair F}

/-- The complex of a vertex without generators is zero. -/
theorem isZero_vertexComplex (hn : ¬(n.diagram.spinGenerators s).Nonempty) :
    Limits.IsZero (vertexComplex n) := by
  have : IsEmpty (n.diagram.spinGenerators s) :=
    isEmpty_coe_sort.2 (not_nonempty_iff_eq_empty.1 hn)
  have : Subsingleton (vertexComplex n).carrier :=
    inferInstanceAs (Subsingleton (n.diagram.spinGenerators s × f.levels →₀ ZMod 2))
  refine ⟨fun C => ⟨⟨⟨VariableComplex.homMk (C := vertexComplex n) (C' := C) 0 ⟨by simp, by simp⟩⟩,
    fun g => ?_⟩⟩, fun C => ⟨⟨⟨VariableComplex.homMk (C := C) (C' := vertexComplex n) 0
      ⟨by simp, by simp⟩⟩, fun g => ?_⟩⟩⟩
  all_goals induction g using Quotient.inductionOn with
    | h g => exact congrArg _ (Subtype.ext (Subsingleton.elim _ _))

/-- **Readings are moved along**: a diffeomorphism of the surface carries a reading of the vertex to
one by the changed map. -/
theorem IsReadVertex.exists_movedPath [Fact (1 ≤ (3 : ℝ≥0∞))] {S S' : TupleSystem E}
    {R R' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
    {a₀ b₀ a₀' b₀' : CircleFamily E} {Y : SurfaceMotion E}
    (hY : Y.Carries m S R a₀ b₀ S' R' a₀' b₀')
    {ψ ψ' : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface} {w : CircleVertex m f S R a₀ b₀}
    (hw : IsReadVertex n ψ w) (hψ : ψ' ∘ Y.map = ψ) (ho : IsOrientationPreservingOn ψ' univ)
    (hk : E.k = 1) : ∃ (M : MovedPath Y S' w) (hs : IsReadVertex n ψ M.source)
      (ht : IsReadVertex n ψ' (M.target hY)), hs.hom hk ≫ M.hom hY = ht.hom hk := by
  have hr : ∀ c : CircleFamily E, (range fun i => range (ψ' ∘ Y.family c i)) =
      range fun i => range (ψ ∘ c i) := fun c => hψ ▸ rfl
  have D' : IsDiagramMarking (withCircles (Y.isDiagramFamily w.isLower)
      (Y.isDiagramFamily w.isUpper) (Y.crosses w.isLower w.isUpper w.crosses)) n.diagram ψ' :=
    ⟨ho, fun j => (congrArg ψ' (congrFun Y.comp_w j)).symm.trans
      ((congrFun hψ _).trans (hw.marking.basepoint j)), (hr _).trans hw.marking.lower,
        (hr _).trans hw.marking.upper⟩
  obtain ⟨r, hr⟩ := exists_circlePath_eq (S' := S') Y.isOrientationPreservingOn rfl Y.comp_w
    (e := hY.equiv w) (fun _ => rfl) (D'.vertexDatum {x | x.1 ∈ S' (Y.family w.lower)
      (Y.family w.upper)})
  let M : MovedPath Y S' w := ⟨D'.surface, D'.vertexDatum _, r, hr⟩
  have hs : IsReadVertex n ψ M.source := ⟨hw.marking, hw.mem, Homeomorph.refl _,
    ⟨mdifferentiable_id, mdifferentiable_id⟩, fun p => congrFun hψ p,
      hr ▸ D'.intertwinesPaths n.path⟩
  have hc : ∀ x, Carries ψ' (hY.equiv w (hs.member x)).1.1 x.1.1 := fun x => by
    obtain ⟨p, σ, hp, hq⟩ := hs.carries_iff.2 (rfl : hs.member x = _)
    exact ⟨Y.map ∘ p, σ, (SymFamily.symmetricMap_mk Y.map p).symm.trans (congrArg _ hp),
      (congrArg (fun φ => SymmetricProductSpace.mk (φ ∘ p ∘ σ)) hψ).trans hq⟩
  have hi : ∀ {z z' : SymmetricProductSpace E.Surface E.d} {x : n.diagram.SymProduct},
      Carries ψ' z x → Carries ψ' z' x → z = z' := fun h h' =>
    (Carries.symm (h := ψ'.toHomeomorph) h).unique (Carries.symm (h := ψ'.toHomeomorph) h')
  have ht : IsReadVertex n ψ' (M.target hY) := ⟨D', fun x y hy => hi (hc x) hy ▸
    (hY.equiv w (hs.member x)).2, Homeomorph.refl _,
    ⟨mdifferentiable_id, mdifferentiable_id⟩, fun _ => rfl, D'.intertwinesPaths n.path⟩
  refine ⟨M, hs, ht, (VariableComplex.homMk_comp (C := vertexComplex n) (C' := M.source.complex)
    (C'' := (M.target hY).complex) _ _).trans ?_⟩
  have key : relabel (ZMod 2) f.levels (hY.equiv w) ∘ₗ chainsOn (ZMod 2) f.levels hs.member =
      chainsOn (ZMod 2) f.levels ht.member :=
    (Finsupp.lmapDomain_comp _ _ _ _).symm.trans (congrArg _ (funext fun x =>
      Prod.ext (ht.carries_iff.1 (hc x.1)) rfl))
  exact (VariableComplex.homMk_eq_iff _ _).2 ((congrArg (AreEquivariantlyHomotopic _ _ _ _ · _)
    key).mpr (ht.isEquivariantChainMap hk).homotopic)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : E.k = 1) (he : F.IsReadOn (E.w m) e)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include e in
/-- A diagram that is read on the surface of another one has circles. -/
theorem genus_pos_of_diffeomorph (hk : E.k = 1) (d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) :
    0 < n.diagram.genus + 1 - 1 := by
  have h1 := E.isOfType.genus_unique ((FloerTheory.AbsoluteGrading.isOfType_surface
    n.diagram).of_homeomorph (d.trans e.symm).toHomeomorph)
  have h2 := E.d_add_one
  have h3 := E.d_pos
  omega

include hk he in
/-- **The vertices are read** in the system of their pair. -/
theorem IsDiagramPair.exists_isReadVertex (h : IsDiagramPair s n.diagram d P)
    (hne : (n.diagram.spinGenerators s).Nonempty) :
    ∃ w : PairVertex e m f P, IsReadVertex n (e.trans d.symm) w := by
  have hd := genus_pos_of_diffeomorph (e := e) hk d
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
  refine FurtherProofs.FloerNaturality.exists_isReadVertex hk
    (he.isOrientationPreservingOn h.isReadOn) ?_ hχ
    (h.isCarriedSystem (hg := hd) hne hχ hk he) (isSidedClass_isPairSetting hk he)
  exact d.toEquiv.symm_apply_eq.2 (he.map_point.trans h.isReadOn.map_point.symm)

/-- Readings in the system of a pair differ by its identifications. -/
theorem IsDiagramPair.hom_comp_vertexIso (h : IsDiagramPair s n.diagram d P)
    {w w' : PairVertex e m f P} (hw : IsReadVertex n (e.trans d.symm) w)
    (hw' : IsReadVertex n (e.trans d.symm) w') :
    hw.hom hk ≫ (vertexIso (isSidedClass_isPairSetting hk he) (hasReferences_isPairSetting hk he)
      w w').hom = hw'.hom hk := by
  by_cases hne : (n.diagram.spinGenerators s).Nonempty
  · have hd := genus_pos_of_diffeomorph (e := e) hk d
    obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
    exact hw.hom_comp_vertexIso hk hχ (h.isCarriedSystem (hg := hd) hne hχ hk he)
      (isSidedClass_isPairSetting hk he) (hasReferences_isPairSetting hk he) hw'
  · exact (isZero_vertexComplex hne).eq_of_src _ _

/-- There is one morphism that is given by all readings. -/
theorem IsDiagramPair.exists_hom (h : IsDiagramPair s n.diagram d P) (v : PairVertex e m f P) :
    ∃ g : vertexComplex n ⟶ v.complex, ∀ w (hw : IsReadVertex n (e.trans d.symm) w),
      hw.hom hk ≫ (vertexIso (isSidedClass_isPairSetting hk he) (hasReferences_isPairSetting hk he)
        w v).hom = g := by
  by_cases hne : (n.diagram.spinGenerators s).Nonempty
  · obtain ⟨w₀, hw₀⟩ := h.exists_isReadVertex hk he hne
    refine ⟨_, fun w hw => Eq.trans ?_ (congrArg (· ≫ (vertexIso (isSidedClass_isPairSetting hk he)
      (hasReferences_isPairSetting hk he) w₀ v).hom) (h.hom_comp_vertexIso hk he hw hw₀))⟩
    rw [Category.assoc, vertexIso_comp]
  · exact ⟨(isZero_vertexComplex hne).to_ _, fun w hw => (isZero_vertexComplex hne).eq_of_src _ _⟩

/-- **The complex of a vertex** in that of its pair of handlebodies. -/
def IsDiagramPair.hom (h : IsDiagramPair s n.diagram d P) (v : PairVertex e m f P) :
    vertexComplex n ⟶ v.complex :=
  (h.exists_hom hk he v).choose

/-- It is given by each reading. -/
theorem IsDiagramPair.hom_eq (h : IsDiagramPair s n.diagram d P) {w : PairVertex e m f P}
    (hw : IsReadVertex n (e.trans d.symm) w) (v : PairVertex e m f P) :
    hw.hom hk ≫ (vertexIso (isSidedClass_isPairSetting hk he) (hasReferences_isPairSetting hk he)
      w v).hom = h.hom hk he v :=
  (h.exists_hom hk he v).choose_spec w hw

/-- **The complex of a vertex is a part** of that of its pair. -/
theorem IsDiagramPair.mono_hom (h : IsDiagramPair s n.diagram d P) (v : PairVertex e m f P) :
    Mono (h.hom hk he v) := by
  by_cases hne : (n.diagram.spinGenerators s).Nonempty
  · obtain ⟨w, hw⟩ := h.exists_isReadVertex hk he hne
    have := hw.mono_hom hk
    exact h.hom_eq hk he hw v ▸ mono_comp _ _
  · exact ⟨fun _ _ _ => (isZero_vertexComplex hne).eq_of_tgt _ _⟩

/-- **Naturality maps on one surface** are read as identities. -/
theorem IsDiagramPair.surface_comp_hom {n' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (hφ : IsSurfaceMap n n' φ) (h₀ : _) {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    (h : IsDiagramPair s n.diagram d P) (h' : IsDiagramPair s n'.diagram d' P)
    (hd : n'.diagram.inclusion ∘ d'.symm = n.diagram.inclusion ∘ d.symm) (v : PairVertex e m f P) :
    VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') φ h₀ ≫ h'.hom hk he v =
      h.hom hk he v := by
  by_cases hne : (n.diagram.spinGenerators s).Nonempty
  · have hg := genus_pos_of_diffeomorph (e := e) hk d
    obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
    by_cases hne' : (n'.diagram.spinGenerators s).Nonempty
    · obtain ⟨w, hw⟩ := h.exists_isReadVertex hk he hne
      obtain ⟨w', hw'⟩ := h'.exists_isReadVertex hk he hne'
      have key := hw.surface_comp_hom hw' hk hχ (h.isCarriedSystem (hg := hg) hne hχ hk he)
        (isSidedClass_isPairSetting hk he) (hasReferences_isPairSetting hk he) hφ h₀
        (funext fun p => congrFun hd (e p))
      rw [← h.hom_eq hk he hw v, ← h'.hom_eq hk he hw' v, ← Category.assoc, key, Category.assoc,
        vertexIso_comp]
    · obtain ⟨-, v, v', g, g', -, -, -⟩ := hφ.isIdentification (isSidedClass_spinTuples hg hχ)
        (hasReferences_spinTuples hg hχ) hχ (isOver_self hg)
      exact ((isZero_vertexComplex hne').of_iso (g ≪≫ vertexIso (isSidedClass_spinTuples hg hχ)
        (hasReferences_spinTuples hg hχ) v v' ≪≫ g'.symm)).eq_of_src _ _
  · exact (isZero_vertexComplex hne).eq_of_src _ _

/-- **Diffeomorphisms of the based surface** change the reading. -/
theorem IsDiagramPair.hom_comp_pairMap {P' : BodyPair F} {g : Diffeo F F}
    (h : IsDiagramPair s n.diagram d P) (hP : BodyPair.move g P = P')
    (h' : IsDiagramPair s n.diagram (d.trans g.toDiffeomorph) P') (v : PairVertex e m f P)
    (v' : PairVertex e m f P') :
    h.hom hk he v ≫ (pairMap hk he hP v v').hom = h'.hom hk he v' := by
  by_cases hne : (n.diagram.spinGenerators s).Nonempty
  · obtain ⟨w, hw⟩ := h.exists_isReadVertex hk he hne
    set ψ := e.trans d.symm
    set ψ' := e.trans (d.trans g.toDiffeomorph).symm
    set Y := readMotion hk he g
    have hY := carries_pair hk he (apply_readMotion hk he g) hP
    have hψ : ψ' ∘ Y.map = ψ := funext fun p =>
      (congrArg (d.trans g.toDiffeomorph).symm (apply_readMotion hk he g p)).symm.trans
        (congrArg d.symm (g.toDiffeomorph.symm_apply_apply (e p)))
    obtain ⟨M, hs, ht, key⟩ := hw.exists_movedPath hY hψ
      (he.isOrientationPreservingOn h'.isReadOn) hk
    have hQ := isSidedClass_isPairSetting hk he (P := P)
    have hR := hasReferences_isPairSetting hk he (P := P)
    have hQ' := isSidedClass_isPairSetting hk he (P := P')
    have hR' := hasReferences_isPairSetting hk he (P := P')
    have hv : (vertexIso hQ hR M.source v).hom ≫ (vertexIso hQ hR v M.source).hom = 𝟙 _ :=
      (vertexIso_comp hQ hR _ _ _).trans (congrArg Iso.hom (vertexIso_self hQ hR M.source))
    have e₁ : (pairMap hk he hP v v').hom = (vertexIso hQ hR v M.source).hom ≫ M.hom hY ≫
        (vertexIso hQ' hR' (M.target hY) v').hom :=
      congrArg Iso.hom (moveIso_eq hY hQ hR hQ' hR' v v' M)
    rw [← h.hom_eq hk he hs v, ← h'.hom_eq hk he ht v', e₁, ← key, Category.assoc, Category.assoc,
      reassoc_of% hv]
  · exact (isZero_vertexComplex hne).eq_of_src _ _

/-- **Vertices that are carried along** have the same reading. -/
theorem IsDiagramPair.push_comp_hom {δ : BasedDiffeomorphism X X} (hδ : δ.PushesForward s s)
    (h : IsDiagramPair s n.diagram d P) (h' : IsDiagramPair s (n.push δ hδ).diagram d P)
    (v : PairVertex e m f P) :
    (pushComplex n hδ).hom ≫ h'.hom (n := n.push δ hδ) hk he v = h.hom hk he v := by
  by_cases hne : (n.diagram.spinGenerators s).Nonempty
  · obtain ⟨w, hw⟩ := h.exists_isReadVertex hk he hne
    have hw' : IsReadVertex (n.push δ hδ) (e.trans d.symm) w :=
      ⟨⟨hw.marking.orientation, hw.marking.basepoint, hw.marking.lower, hw.marking.upper⟩,
        fun x y hy => hw.mem ⟨x.1, (n.spinGenerators_push hδ).symm ▸ x.2⟩ hy, hw.path⟩
    rw [← h.hom_eq hk he hw v, ← h'.hom_eq (n := n.push δ hδ) hk he hw' v, ← Category.assoc]
    refine congrArg (· ≫ (vertexIso _ _ w v).hom) ?_
    have key : chainsOn (ZMod 2) f.levels hw'.member ∘ₗ (n.pushChains hδ).toLinearMap =
        chainsOn (ZMod 2) f.levels hw.member := by
      refine Finsupp.lhom_ext fun p r => ?_
      refine (congrArg (chainsOn (ZMod 2) f.levels hw'.member)
        (Finsupp.domLCongr_single _ p r)).trans (Finsupp.mapDomain_single.trans
          (Eq.trans ?_ Finsupp.mapDomain_single.symm))
      exact congrArg (Finsupp.single · r) (Prod.ext (hw.carries_iff.1
        (hw'.carries_iff.2 rfl : Carries _ _ p.1.1.1)) rfl)
    refine (VariableComplex.homMk_comp (C := vertexComplex n) (C' := vertexComplex (n.push δ hδ))
      (C'' := w.complex) _ _).trans ?_
    exact (VariableComplex.homMk_eq_iff _ _).2 ((congrArg (AreEquivariantlyHomotopic _ _ _ _ · _)
      key).mpr (hw.isEquivariantChainMap hk).homotopic)
  · exact (isZero_vertexComplex hne).eq_of_src _ _

end FurtherProofs.FloerNaturality
