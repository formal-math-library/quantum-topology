/-
The complex at the conjugate of a vertex is read from the other side.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.PairMirrors
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.ConjugateSteps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairReadings

/-!
# Conjugate vertices from the other side

Let a diagram in a based manifold be read on a based surface.  Then the conjugate diagram is read on
the surface with the opposite orientation, and its pair of handlebodies is the same pair from the
other side.  The isomorphism of the complex at a vertex with that at the conjugate vertex is the
isomorphism of the complexes of the two pairs.

## Main results

* `FurtherProofs.FloerNaturality.IsReadVertex.exists_mirroredPath`: readings of a vertex and of
  its conjugate.
* `FurtherProofs.FloerNaturality.IsDiagramPair.hom_comp_pairMirror`: the complexes.
-/

open CategoryTheory Set Function Canon HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
  FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

section Surface

variable (T : Type) [TopologicalSpace T] [B : ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]

/-- The identity from the conjugate of the conjugate of a surface. -/
abbrev conjConj : ConjSurface (ConjSurface T) ≃ₜ T :=
  (toConj (ConjSurface T)).symm.trans (toConj T).symm

omit [RiemannSurface T] [Nonempty T] in
/-- It is biholomorphic. -/
theorem mdifferentiable_conjConj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (conjConj T) ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (conjConj T).symm := by
  have key : ∀ (A : ChartedSpace ℂ T) (_ : A = B),
      @MDifferentiable ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) T _ A ℂ _ _ ℂ _ 𝓘(ℂ) T _ B id ∧
        @MDifferentiable ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) T _ B ℂ _ _ ℂ _ 𝓘(ℂ) T _ A id := by
    rintro _ rfl
    exact ⟨mdifferentiable_id, mdifferentiable_id⟩
  exact key _ (chartedSpace_conjSurface_conjSurface T)

variable {T} {n n' : ℕ}

/-- The conjugate of a path that is, up to the number of points, the conjugate of another one. -/
theorem intertwinesPaths_conjConj
    {J : EndomorphismPath 𝓘(ℝ, Fin n' → ℂ) (SymmetricProductSpace T n')}
    {L : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace (ConjSurface T) n)} (e : n' = n)
    (h : IntertwinesPaths (Homeomorph.refl (ConjSurface T)) L (conjStructures J)) :
    IntertwinesPaths (conjConj T) (conjStructures L) J := by
  have hT := isAntiBiholomorphic_toConj (S := T)
  have hT' := isAntiBiholomorphic_toConj (S := ConjSurface T)
  have h₁ := ((intertwinesPaths_conjPath hT' L).symm
    ⟨symDiffeomorph hT' n, fun x => (carries_iff_eq _ x _).2 rfl⟩).reverse
  have h₂ := (intertwinesPaths_conjPath hT J).symm
    ⟨symDiffeomorph hT n', fun x => (carries_iff_eq _ x _).2 rfl⟩
  simp only [sub_sub_cancel, neg_neg] at h₁
  have hk : ∃ G : SymmetricProductSpace (ConjSurface T) n' ≃ₘ^∞⟮𝓘(ℝ, Fin n' → ℂ),
      𝓘(ℝ, Fin n' → ℂ)⟯ SymmetricProductSpace T n', ∀ x, Carries (toConj T).symm x (G x) :=
    ⟨symDiffeomorph hT.symm n', fun x => (carries_iff_eq _ x _).2 rfl⟩
  obtain ⟨F, hF⟩ := exists_diffeomorph_carries_of_mdifferentiable
    (h := Homeomorph.refl (ConjSurface T)) mdifferentiable_id mdifferentiable_id e
  exact h₁.comp (h.reverse.comp h₂ ⟨F, hF⟩ hk)
    ⟨symDiffeomorph hT'.symm n, fun x => (carries_iff_eq _ x _).2 rfl⟩
    ⟨F.trans hk.choose, fun x => (hF x).comp (hk.choose_spec _)⟩

end Surface

variable {X : BasedThreeManifold} {f : Flavour} {t t' : X.SpinClass}
  (ht : SmoothEulerStructure.conj t = t') {E : PointedDiagram} {m : Fin E.k} {n : FloerVertex X f t}

/-- The images of the circles that are carried to some circles. -/
private theorem range_mirror {S T : Type} {N k : ℕ} {X : S → S} {ψ : S → T} {T' : Type} {κ : T → T'}
    {ψ' : S → T'} (h : ∀ x, ψ' (X x) = κ (ψ x)) {c : Fin k → Circle → S} {u : Fin N → Circle → T}
    (hc : (range fun i => range (ψ ∘ c i)) = range (range ∘ u)) :
    (range fun i => range (ψ' ∘ fun x => X (c i x))) = range (range ∘ fun i => κ ∘ u i) := by
  have h₁ : (fun i => range (ψ' ∘ fun x => X (c i x))) = image κ ∘ fun i => range (ψ ∘ c i) :=
    funext fun i => (congrArg range (funext fun x => h (c i x))).trans (range_comp κ (ψ ∘ c i))
  have h₂ : (range ∘ fun i => κ ∘ u i) = image κ ∘ range ∘ u := funext fun i => range_comp _ _
  rw [h₁, h₂]
  exact (range_comp _ _).trans ((congrArg _ hc).trans (range_comp _ _).symm)

/-- **Readings from the other side**: a diffeomorphism that reverses the orientation carries a
reading of the vertex to one of the conjugate vertex. -/
theorem IsReadVertex.exists_mirroredPath [Fact (1 ≤ (3 : ℝ≥0∞))] {S S' : TupleSystem E}
    {R R' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
    {a₀ b₀ a₀' b₀' : CircleFamily E} {Y : SurfaceMirror E}
    (hY : Y.Carries m S R a₀ b₀ S' R' a₀' b₀') (hR' : IsSidedClass m S' R')
    {ψ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface}
    {ψ' : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (conjugateVertex ht n).diagram.Surface}
    {w : CircleVertex m f S R a₀ b₀} (hw : IsReadVertex n ψ w)
    (hψ : ∀ x, ψ' (Y.map x) = conjugateHomeomorph n.diagram (ψ x))
    (ho : IsOrientationPreservingOn ψ' univ) (hk : E.k = 1) :
    ∃ (M : MirroredPath Y S' w) (h : IsReadVertex n ψ M.source)
      (h' : IsReadVertex (conjugateVertex ht n) ψ' (M.target hY hR')),
        h.hom hk ≫ M.hom hY hR' = (conjugateIso ht n).hom ≫ h'.hom hk := by
  have D : IsDiagramMarking (withCircles (Y.isDiagramFamily w.isUpper) (Y.isDiagramFamily w.isLower)
      (Y.crosses w.isLower w.isUpper w.crosses)) (conjugateVertex ht n).diagram ψ' :=
    ⟨ho, fun j => (congrArg ψ' (congrFun Y.comp_w j)).symm.trans
      ((hψ _).trans (congrArg (conjugateHomeomorph n.diagram) (hw.marking.basepoint j))),
      range_mirror hψ hw.marking.upper, range_mirror hψ hw.marking.lower⟩
  obtain ⟨r, hr⟩ := exists_circlePath_conj (S' := S') Y.det_neg rfl Y.comp_w (e := hY.equiv w)
    (fun _ => rfl) (D.vertexDatum {x | x.1 ∈ S' (Y.family w.upper) (Y.family w.lower)})
  let M : MirroredPath Y S' w := ⟨D.surface, D.vertexDatum _, r, hr⟩
  have h : IsReadVertex n ψ M.source := ⟨hw.marking, hw.mem, conjConj n.diagram.Surface,
    mdifferentiable_conjConj _, hψ, hr ▸ intertwinesPaths_conjConj D.points_eq
      (D.intertwinesPaths (conjugateVertex ht n).path)⟩
  -- the generators of the conjugate diagram
  obtain ⟨e, he, hη⟩ := (isConjugate_conjugateVertex ht n).exists_equiv ht (conj_symm ht)
  have hc : ∀ x, Carries ψ' (hY.equiv w (h.member x)).1.1 (e x).1.1 := fun x => by
    obtain ⟨p, σ, hp, hq⟩ := (h.carries_iff.2 (rfl : h.member x = _)).comp ((he x _).2 rfl)
    exact ⟨Y.map ∘ p, σ, (SymFamily.symmetricMap_mk Y.map p).symm.trans (congrArg _ hp),
      (congrArg (fun φ => SymmetricProductSpace.mk (φ ∘ p ∘ σ)) (funext hψ)).trans hq⟩
  have hi : ∀ {z z' : SymmetricProductSpace E.Surface E.d}
      {x : (conjugateVertex ht n).diagram.SymProduct}, Carries ψ' z x → Carries ψ' z' x → z = z' :=
    fun h h' => (Carries.symm (h := ψ'.toHomeomorph) h).unique
      (Carries.symm (h := ψ'.toHomeomorph) h')
  have h' : IsReadVertex (conjugateVertex ht n) ψ' (M.target hY hR') := ⟨D, fun x y hy => by
    obtain ⟨x, rfl⟩ := e.surjective x
    exact hi (hc x) hy ▸ (hY.equiv w (h.member x)).2, Homeomorph.refl _,
    ⟨mdifferentiable_id, mdifferentiable_id⟩, fun _ => rfl,
      D.intertwinesPaths (conjugateVertex ht n).path⟩
  refine ⟨M, h, h', (VariableComplex.homMk_comp (C := vertexComplex n) (C' := M.source.complex)
    (C'' := (M.target hY hR').complex) _ _).trans (Eq.trans ?_ (VariableComplex.homMk_comp
      (C := vertexComplex n) (C' := vertexComplex (conjugateVertex ht n))
      (C'' := (M.target hY hR').complex) _ _).symm)⟩
  have key : relabel (ZMod 2) f.levels (hY.equiv w) ∘ₗ chainsOn (ZMod 2) f.levels h.member =
      chainsOn (ZMod 2) f.levels h'.member ∘ₗ (conjugationEquiv ht n).toLinearMap := by
    rw [conjugationEquiv_toLinearMap, hη]
    refine (Finsupp.lmapDomain_comp _ _ _ _).symm.trans (Eq.trans ?_
      (Finsupp.lmapDomain_comp _ _ (Prod.map e id) (Prod.map h'.member id)))
    exact congrArg _ (funext fun x => Prod.ext (h'.carries_iff.1 (hc x.1)) rfl)
  congr 1

variable {F : BasedSurface} {P P' : BodyPair F} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {d' : (conjugateVertex ht n).diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The complex at the conjugate vertex** is read in that of the pair from the other side. -/
theorem IsDiagramPair.hom_comp_pairMirror (hk : E.k = 1) (he : F.IsReadOn (E.w m) e)
    {g : Diffeo F.reverse F} (hP : BodyPair.move g P.turn = P') (h : IsDiagramPair t n.diagram d P)
    (h' : IsDiagramPair t' (conjugateVertex ht n).diagram d' P')
    (hd : ∀ x, d' (conjugateHomeomorph n.diagram x) = g (d x)) (v : PairVertex e m f P)
    (v' : PairVertex e m f P') : h.hom hk he v ≫ (pairMirror hk he hP v v').hom =
      (conjugateIso ht n).hom ≫ h'.hom hk he v' := by
  by_cases hne : (n.diagram.spinGenerators t).Nonempty
  · obtain ⟨w, hw⟩ := h.exists_isReadVertex hk he hne
    set Y := readMirror hk he g
    have hY := carries_mirror hk he (apply_readMirror hk he g) hP
    have hψ : ∀ x, e.trans d'.symm (Y.map x) =
        conjugateHomeomorph n.diagram (e.trans d.symm x) := fun x =>
      d'.toEquiv.symm_apply_eq.2 ((apply_readMirror hk he g x).symm.trans
        ((congrArg g (d.apply_symm_apply (e x))).symm.trans (hd _).symm))
    have hQ := isSidedClass_isPairSetting hk he (P := P)
    have hR := hasReferences_isPairSetting hk he (P := P)
    have hQ' := isSidedClass_isPairSetting hk he (P := P')
    have hR' := hasReferences_isPairSetting hk he (P := P')
    obtain ⟨M, hs, ht', key⟩ := hw.exists_mirroredPath ht hY hQ' hψ
      (he.isOrientationPreservingOn h'.isReadOn) hk
    have hv : (vertexIso hQ hR M.source v).hom ≫ (vertexIso hQ hR v M.source).hom = 𝟙 _ :=
      (vertexIso_comp hQ hR _ _ _).trans (congrArg Iso.hom (vertexIso_self hQ hR M.source))
    have e₁ : (pairMirror hk he hP v v').hom = (vertexIso hQ hR v M.source).hom ≫ M.hom hY hQ' ≫
        (vertexIso hQ' hR' (M.target hY hQ') v').hom :=
      congrArg Iso.hom (mirrorIso_eq hY hQ' hQ hR hR' v v' M)
    rw [← h.hom_eq hk he hs v, ← h'.hom_eq hk he ht' v', e₁, ← Category.assoc (conjugateIso ht n).hom,
      ← key, Category.assoc, Category.assoc, reassoc_of% hv]
  · exact (isZero_vertexComplex hne).eq_of_src _ _

end FurtherProofs.FloerNaturality
