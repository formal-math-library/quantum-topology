/-
Twisted groups of balanced diagrams carried along diffeomorphisms.
-/
import Canon.Lemmas.FloerApplications.Sutured.Split.OverlapRegions
import Canon.Lemmas.FloerTheory.SuturedRefined.Diffeo.Proofs.Carried
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.Systems
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.Moves
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Diffeomorphism

/-!
# Diffeomorphic diagrams carry the twisted groups

An orientation preserving diffeomorphism of the surfaces that carries the circles of a balanced
diagram onto those of another carries every capping over.  For diffeomorphic diagrams of one sutured
manifold a map to the circle has domains that correspond, so the twisted groups of the chosen
generators pass in both directions.

## Main results

* `FurtherNotions.SuturedTransfer.isMapDomain_comp_iff`: the domains of a map correspond.
* `FurtherNotions.SuturedTransfer.carriesTwistedGroups_of_areDiffeomorphic`: diffeomorphic diagrams.
-/

open Set Function HeegaardFloer FloerAnalysis FarFloer FarFloer.Sutured
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FarFloer.Based (BasedDiagram cappedDiagram isAdmissible_cappedDiagram)
open FurtherTheory.SuturedGraded
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {O : Set γ.Spinc} {D D' : BalancedDiagram γ}
  {η : C(OnePoint ((𝓡∂ 3).interior M), Circle)}

/-- A pointed diffeomorphism carries the points off the circles to those off the circles. -/
theorem apply_mem_offCurves_iff {P Q : BasedDiagram}
    {e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} (h : P.IsPointedDiffeomorphism Q e)
    (q : P.Surface) : e q ∈ offCurves (range ∘ Q.lower) (range ∘ Q.upper) ↔
      q ∈ offCurves (range ∘ P.lower) (range ∘ P.upper) := by
  have hc : ∀ {n n' : ℕ} {a : Fin n → Circle → P.Surface} {b : Fin n' → Circle → Q.Surface},
      range (fun i => range (e ∘ a i)) = range (range ∘ b) →
      ((e q ∈ ⋃ i, range (b i)) ↔ q ∈ ⋃ i, range (a i)) := fun {n n' a b} hab => by
    have h1 : ⋃ i, range (b i) = e '' ⋃ i, range (a i) := by
      rw [image_iUnion, ← sUnion_range, ← sUnion_range]
      refine congrArg sUnion (hab.symm.trans (congrArg range (funext fun i => range_comp e (a i))))
    rw [h1]
    exact (show Injective e from e.injective).mem_set_image
  exact not_congr (or_congr (hc h.2.1) (hc h.2.2.1))

/-- The inverse of a pointed diffeomorphism is one. -/
theorem isPointedDiffeomorphism_symm {P Q : BasedDiagram}
    {e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} (h : P.IsPointedDiffeomorphism Q e) :
    Q.IsPointedDiffeomorphism P e.symm := by
  obtain ⟨ho, hl, hu, hw⟩ := h
  have key : ∀ {n m : ℕ} {a : Fin n → Circle → P.Surface} {b : Fin m → Circle → Q.Surface},
      range (fun i => range (e ∘ a i)) = range (range ∘ b) →
      range (fun i => range (e.symm ∘ b i)) = range (range ∘ a) := by
    intro n m a b h
    have := congrArg (fun A => image e.symm '' A) h.symm
    simp only [← range_comp] at this
    refine Eq.trans ?_ (this.trans ?_)
    · exact congrArg range (funext fun i => range_comp _ _)
    · exact congrArg range (funext fun i => by simp [range_comp, image_image])
  exact ⟨fun p _ => BP.det_mfderiv_symm_pos e (fun q => ho q (mem_univ q)) p, key hl, key hu, by
    simp [← hw, image_image]⟩

/-- **The domains of a map correspond** along an isotopy from one diagram to the other. -/
theorem isMapDomain_comp_iff (e : D.Surface ≃ₜ D'.Surface) {H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => H a.1 a.2))
    (h0 : ∀ q, H 0 q = q) (he : ∀ z, D'.inclusion (e z) = H 1 (D.inclusion z))
    (hl : e '' circleSet D.lower = circleSet D'.lower)
    (hu : e '' circleSet D.upper = circleSet D'.upper) {P : D'.Surface → ℤ} :
    IsMapDomain D η (P ∘ e) ↔ IsMapDomain D' η P := by
  have key : ∀ {Q : D'.Surface → ℤ}, IsMapDomain D' η Q → IsMapDomain D η (Q ∘ e) :=
    fun ⟨θ, h1, hθ, hQ⟩ => ⟨θ, h1, hθ, hQ.of_isotopy h1 e hH h0 he hl hu⟩
  refine ⟨fun h => ?_, key⟩
  obtain ⟨Q, hQ⟩ := exists_isMapDomain D' η
  refine hQ.congr fun z hz => Eq.symm ?_
  have := h.eq (key hQ) (z := e.symm z) fun hz' => hz <| by
    rw [← hl, ← hu, ← image_union]
    exact ⟨_, hz', e.apply_symm_apply z⟩
  simpa using this

/-- **A capping carried over** by a diffeomorphism of surfaces that carries circles to circles. -/
theorem exists_transportedCapping (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (hdet : ∀ z, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z : ℂ →L[ℝ] ℂ).det)
    (hl : e '' circleSet D.lower = circleSet D'.lower)
    (hu : e '' circleSet D.upper = circleSet D'.upper) (h : 0 < D.size) (h' : 0 < D'.size)
    {K : Set D.Surface} {L : Set D'.Surface} (C' : D'.Capping L) (hL : IsCompact L)
    (hsub : e '' K ⊆ L) :
    ∃ (C : D.Capping K) (f : C'.Closed ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Closed),
      (cappedDiagram C' h').IsPointedDiffeomorphism (cappedDiagram C h) f ∧
        (∀ x ∈ C.map.source, e x ∈ C'.map.source ∧ C.map x = f (C'.map (e x))) ∧
        ∀ x, e x ∈ L → x ∈ C.map.source := by
  have : T2Space D'.Surface := D'.t2Space_surface
  obtain ⟨Y, _, _, _, _, _, f, ι, hfdet, hι, hmap, hbase⟩ :=
    Surface.CapOff.exists_transported C'.isCapOff
      (hL.union ((D'.isCompact_iUnion_range D'.isCurveFamily_lower).union
        (D'.isCompact_iUnion_range D'.isCurveFamily_upper))) e.symm
      (BP.det_mfderiv_symm_pos e hdet)
  have hback : ∀ {A : Set D.Surface}, e '' A ⊆
      L ∪ ((⋃ i, range (D'.lower i)) ∪ ⋃ j, range (D'.upper j)) → A ⊆ ι.source := fun hA x hx =>
    hι.subset_source ⟨e x, hA (mem_image_of_mem e hx), e.symm_apply_apply x⟩
  let C : D.Capping K :=
    { Closed := Y
      map := ι
      isCapOff :=
        ⟨union_subset (hback (hsub.trans subset_union_left))
            (union_subset (hback (hl.subset.trans (subset_union_left.trans subset_union_right)))
              (hback (hu.subset.trans (subset_union_right.trans subset_union_right)))),
          hι.isCompact_closure, hι.mdifferentiableOn, hι.mdifferentiableOn_symm,
          hι.isConnected_compl, hι.interior_compl_nonempty⟩
      base := f C'.base
      base_notMem := hbase _ C'.base_notMem }
  have hpt : ∀ x ∈ C.map.source, e x ∈ C'.map.source ∧ C.map x = f (C'.map (e x)) := fun x hx => by
    obtain ⟨h1, h2⟩ := hmap (e x) (by rwa [e.symm_apply_apply])
    rw [e.symm_apply_apply] at h2
    exact ⟨h1, h2⟩
  have hset : ∀ {c : Fin D.size → Circle → D.Surface} {c' : Fin D'.size → Circle → D'.Surface},
      (∀ i, range (c i) ⊆ C.map.source) → e '' circleSet c = circleSet c' →
      circleSet (fun i => C.map ∘ c i) = f '' circleSet fun i => C'.map ∘ c' i := by
    intro c c' hc h
    rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← h, image_image, image_image]
    exact image_congr fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact (hpt x (hc i hi)).2
  refine ⟨C, f, ⟨fun x _ => hfdet x,
    Nodes.range_range_comp_eq_of_circleSet_eq f.toHomeomorph C'.lower_isSmoothEmbedding
      C.lower_isSmoothEmbedding C'.lower_disjoint C.lower_disjoint (hset C.lower_mem_source hl),
    Nodes.range_range_comp_eq_of_circleSet_eq f.toHomeomorph C'.upper_isSmoothEmbedding
      C.upper_isSmoothEmbedding C'.upper_disjoint C.upper_disjoint
        (hset C.upper_mem_source hu), ?_⟩,
    hpt, fun x hx => hback (A := {x}) (by simpa using Or.inl hx) rfl⟩
  show f '' range ![C'.base] = range ![f C'.base]
  simp

section Capping

variable [Nonempty D.Surface] [Nonempty D'.Surface] {e : D.Surface ≃ D'.Surface}
  {K : Set D.Surface} {L : Set D'.Surface} {C : D.Capping K} {C' : D'.Capping L} {h : 0 < D.size}
  {h' : 0 < D'.size} {f : C'.Closed ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Closed}

omit [Nonempty D.Surface] [Nonempty D'.Surface] in
/-- Functions that vanish off the domain of the carried capping have corresponding extensions. -/
theorem extend_comp_of_transported (hpt : ∀ x ∈ C.map.source, e x ∈ C'.map.source ∧
      C.map x = f (C'.map (e x))) {g : D'.Surface → ℤ} (hg : ∀ x ∉ C.map.source, g (e x) = 0)
    (q : C'.Closed) : C.extend (g ∘ e) (f q) = C'.extend g q := by
  have hf : Injective f := f.injective
  have hmem : f q ∈ C.map.target → ∃ x ∈ C.map.source, q = C'.map (e x) := fun hq =>
    ⟨C.map.symm (f q), C.map.map_target hq, hf (by
      rw [← (hpt _ (C.map.map_target hq)).2, C.map.right_inv hq])⟩
  by_cases hq : q ∈ C'.map.target
  · obtain ⟨y, hy, rfl⟩ : ∃ y ∈ C'.map.source, C'.map y = q :=
      ⟨_, C'.map.map_target hq, C'.map.right_inv hq⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [C'.extend_map g hy]
    by_cases hx : x ∈ C.map.source
    · rw [← (hpt x hx).2, C.extend_map _ hx, comp_apply]
    · rw [C.extend_of_notMem _ fun hq => ?_]
      · exact (hg x hx).symm
      · obtain ⟨x', hx', he⟩ := hmem hq
        rw [e.injective (C'.map.injOn hy (hpt x' hx').1 he)] at hx
        exact hx hx'
  · rw [C'.extend_of_notMem g hq, C.extend_of_notMem _ fun h => ?_]
    obtain ⟨x, hx, rfl⟩ := hmem h
    exact hq (C'.map.map_source (hpt x hx).1)

omit [Nonempty D.Surface] [Nonempty D'.Surface] in
/-- **The signs of characters correspond** on a capping that is carried over. -/
theorem cappedCharRule_comp_iff
    (hf : (cappedDiagram C' h').IsPointedDiffeomorphism (cappedDiagram C h) f)
    (hpt : ∀ x ∈ C.map.source, e x ∈ C'.map.source ∧ C.map x = f (C'.map (e x)))
    (hL : ∀ x, e x ∈ L → x ∈ C.map.source) (hout : D'.outerRegionsᶜ ⊆ L)
    (hmap : ∀ (η : C(OnePoint ((𝓡∂ 3).interior M), Circle)) P,
      IsMapDomain D η (P ∘ e) ↔ IsMapDomain D' η P)
    (χ : Character M) (F : C.Closed → ℤ) (ε : ℤˣ) :
    cappedCharRule C' h' χ (F ∘ f) ε ↔ cappedCharRule C h χ F ε := by
  have hoff : ∀ q, f q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper) ↔
      q ∈ offCurves (range ∘ C'.lower) (range ∘ C'.upper) := apply_mem_offCurves_iff hf
  have hzero : ∀ {g : D'.Surface → ℤ} {η}, IsMapDomain D' η g → ∀ x ∉ C.map.source, g (e x) = 0 :=
    fun hη x hx => hη.isPeriodicDomain.2.1 _ (by_contra fun h => hx (hL x (hout h)))
  constructor
  · rintro ⟨g, ⟨η, hη, rfl⟩, hg⟩
    refine ⟨g ∘ e, ⟨η, (hmap η g).2 hη, rfl⟩, fun q hq => ?_⟩
    obtain ⟨q, rfl⟩ := f.surjective q
    exact (hg q ((hoff q).1 hq)).trans
      (extend_comp_of_transported hpt (hzero hη) q).symm
  · rintro ⟨g, ⟨η, hη, rfl⟩, hg⟩
    have he : (g ∘ e.symm) ∘ e = g := funext fun x => congrArg g (e.symm_apply_apply x)
    have hη' := (hmap η (g ∘ e.symm)).1 (he.symm ▸ hη)
    refine ⟨g ∘ e.symm, ⟨η, hη', rfl⟩, fun q hq => ?_⟩
    rw [← extend_comp_of_transported hpt (hzero hη') q, he]
    exact hg (f q) ((hoff q).2 hq)

end Capping

/-- **The twisted groups are carried along a diffeomorphism of the surfaces** that carries circles
to circles and keeps the chosen generators and the domains of maps to the circle. -/
theorem carriesTwistedGroups_of_surfaceDiffeomorph
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (hdet : ∀ z, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z : ℂ →L[ℝ] ℂ).det)
    (hl : e '' circleSet D.lower = circleSet D'.lower)
    (hu : e '' circleSet D.upper = circleSet D'.upper)
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (hclass : ∀ (x : D.Generator) (y : D'.Generator) (p : Fin D.size → D.Surface)
      (q : Fin D'.size → D'.Surface), SymmetricProductSpace.mk p = (x : D.SymProduct) →
        SymmetricProductSpace.mk q = (y : D'.SymProduct) → range (e ∘ p) = range q →
          (x ∈ generatorsIn O D ↔ y ∈ generatorsIn O D'))
    (hmap : ∀ (η : C(OnePoint ((𝓡∂ 3).interior M), Circle)) P,
      IsMapDomain D η (P ∘ e) ↔ IsMapDomain D' η P) : CarriesTwistedGroups O D D' := by
  intro _ _ h h' K hK
  refine ⟨e '' K ∪ D'.outerRegionsᶜ, (hK.image e.continuous).union
    (isCompact_compl_outerRegions D'), fun {L} C' hL hsub => ?_⟩
  obtain ⟨C, f, hf, hpt, hLC⟩ := exists_transportedCapping e hdet hl hu h h' C' hL
    (subset_union_left.trans hsub)
  have hrule := cappedCharRule_comp_iff (e := e.toEquiv) hf hpt hLC
    (subset_union_right.trans hsub) hmap
  have hgen : ∀ (u : (cappedDiagram C' h').Generator) (v : (cappedDiagram C h).Generator),
      SymmetricProductSpace.points v.1 = (SymmetricProductSpace.points u.1).map f →
        (u ∈ cappedIn O C' h' ↔ v ∈ cappedIn O C h) := fun u v huv => by
    obtain ⟨y, rfl⟩ := C'.generatorEquiv.surjective u
    obtain ⟨x, rfl⟩ := C.generatorEquiv.surjective v
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (x : D.SymProduct)
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective (y : D'.SymProduct)
    obtain ⟨σ, -, hσ, -⟩ := D.exists_perm_mem_circles hp
    obtain ⟨σ', -, hσ', -⟩ := D'.exists_perm_mem_circles hq
    refine (C'.generatorEquiv.injective.mem_set_image).trans
      ((hclass x y p q hp hq ?_).symm.trans C.generatorEquiv.injective.mem_set_image.symm)
    have hps : ∀ k, p k ∈ C.map.source := fun k => C.lower_mem_source _ (hσ k)
    have hqs : range q ⊆ C'.map.source :=
      range_subset_iff.2 fun k => C'.lower_mem_source _ (hσ' k)
    rw [BalancedDiagram.Capping.coe_generatorEquiv, BalancedDiagram.Capping.coe_generatorEquiv,
      ← hp, ← hq] at huv
    change (SymmetricProductSpace.points (SymmetricProductSpace.mk p)).map C.map =
      ((SymmetricProductSpace.points (SymmetricProductSpace.mk q)).map C'.map).map f at huv
    have himg : C'.map '' range (e ∘ p) = C'.map '' range q := by
      refine (show Injective f from f.injective).image_injective ?_
      rw [← range_comp, ← range_comp, ← range_comp, ← range_comp]
      ext z
      have h1 := (iff_of_eq (congrArg (z ∈ ·) huv))
      simp only [Multiset.mem_map, SymmetricProductSpace.mem_points_mk, exists_exists_eq_and] at h1
      exact (exists_congr fun k => by rw [(hpt _ (hps k)).2]; rfl).symm.trans h1
    exact (C'.map.injOn.image_eq_image_iff (range_subset_iff.2 fun k => (hpt _ (hps k)).1) hqs).1
      himg
  have hA := isAdmissible_cappedDiagram C h hD
  have hA' := isAdmissible_cappedDiagram C' h' hD'
  refine ⟨C, fun G hG => ?_, fun G hG => ?_⟩
  · refine hG.of_isPointedDiffeomorphism f.symm hA hA' (isPointedDiffeomorphism_symm hf)
      (isClassClosed_cappedIn C h) (isClassClosed_cappedIn C' h') (fun v u huv => ?_)
      (fun χ F ε => ?_) (fun χ => isTotalOn_cappedCharRule C' h' χ _)
      fun χ p => exists_isTwist_cappedCharRule C h χ _ p
    · refine (hgen u v ?_).symm
      rw [huv, Multiset.map_map]
      exact ((Multiset.map_congr rfl fun p _ => f.apply_symm_apply p).trans
        (Multiset.map_id' _)).symm
    · refine (hrule χ (F ∘ f.symm) ε).symm.trans (iff_of_eq ?_)
      exact congrArg (cappedCharRule C' h' χ · ε)
        (funext fun q => congrArg F (f.symm_apply_apply q))
  · exact hG.of_isPointedDiffeomorphism f hA' hA hf (isClassClosed_cappedIn C' h')
      (isClassClosed_cappedIn C h) hgen hrule (fun χ => isTotalOn_cappedCharRule C h χ _)
      fun χ p => exists_isTwist_cappedCharRule C' h' χ _ p

/-- **Diffeomorphic diagrams carry the twisted groups** in both directions, when classes of
crossings depend on the curves only. -/
theorem carriesTwistedGroups_of_areDiffeomorphic
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s)
    (O : Set γ.Spinc) (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (hdiff : D.AreDiffeomorphic D') :
    CarriesTwistedGroups O D D' ∧ CarriesTwistedGroups O D' D := by
  obtain ⟨H, hH, h0, hpres, hS, hsize, σ, τ, hc⟩ := hdiff
  obtain ⟨e, he⟩ := BalancedDiagram.exists_surfaceDiffeomorph D D' (H 1) hS
  have hdet := BalancedDiagram.det_mfderiv_pos_of_maps_diagram (H 1)
    (BalancedDiagram.preserves_of_diagram_isotopy H hH h0 1) (hpres 1).2.1 (hpres 1).2.2 e he
  have hH1 : ∀ A : Set D.Surface, H 1 '' (D.inclusion '' A) = D'.inclusion '' (e '' A) := by
    intro A
    rw [image_image, image_image]
    exact image_congr fun z _ => (he z).symm
  have hcirc : ∀ {c : Fin D.size → Circle → D.Surface} {c' : Fin D'.size → Circle → D'.Surface}
      (π : Fin D.size ≃ Fin D.size),
      (∀ i, H 1 '' range (D.inclusion ∘ c i) =
        range (D'.inclusion ∘ c' (Fin.cast hsize.symm (π i)))) →
      e '' circleSet c = circleSet c' := by
    intro c c' π hπ
    rw [circleSet, circleSet, image_iUnion,
      ← (π.trans (finCongr hsize.symm)).surjective.iUnion_comp fun i => range (c' i)]
    refine iUnion_congr fun i => D'.isEmbedding.injective.image_injective ?_
    rw [← hH1, ← range_comp D.inclusion, hπ, range_comp]
    rfl
  have hl : e '' circleSet D.lower = circleSet D'.lower := hcirc σ fun i => (hc i).1
  have hu : e '' circleSet D.upper = circleSet D'.upper := hcirc τ fun i => (hc i).2
  have hclass : ∀ (x : D.Generator) (y : D'.Generator) (p : Fin D.size → D.Surface)
      (q : Fin D'.size → D'.Surface), SymmetricProductSpace.mk p = (x : D.SymProduct) →
        SymmetricProductSpace.mk q = (y : D'.SymProduct) → range (e ∘ p) = range q →
          (x ∈ generatorsIn O D ↔ y ∈ generatorsIn O D') := by
    intro x y p q hp hq hpq
    obtain ⟨s, hs, -⟩ := D.existsUnique_isGeneratorSpinc x
    obtain ⟨y', q', hq', hrange, hs'⟩ := hasClassAt_image (fun _ _ hR _ _ => hfield hR) H hH h0
      (fun t i => (hpres t).2.2 i) hS hsize σ τ hc
      (⟨x, p, hp, rfl, hs⟩ : D.HasClassAt (range (D.inclusion ∘ p)) s)
    obtain ⟨-, -, -, -, hinj⟩ := D'.exists_perm_mem_circles hq
    obtain ⟨-, -, -, -, hinj'⟩ := D'.exists_perm_mem_circles hq'
    rw [range_comp D.inclusion, hH1, ← range_comp e, hpq, range_comp] at hrange
    obtain rfl : y' = y := Subtype.ext (hq'.symm.trans
      ((SmallIsotopy.mk_eq_mk_of_range_eq hinj' hinj
        (D'.isEmbedding.injective.image_injective hrange)).trans hq))
    exact mem_generatorsIn_congr hs hs'
  have hmap : ∀ (η : C(OnePoint ((𝓡∂ 3).interior M), Circle)) P,
      IsMapDomain D η (P ∘ e) ↔ IsMapDomain D' η P := fun η P =>
    isMapDomain_comp_iff e.toHomeomorph hH h0 he hl hu
  refine ⟨carriesTwistedGroups_of_surfaceDiffeomorph e hdet hl hu hD hD' hclass hmap,
    carriesTwistedGroups_of_surfaceDiffeomorph e.symm (BP.det_mfderiv_symm_pos e hdet) ?_ ?_ hD' hD
      (fun y x q p hq hp hqp => (hclass x y p q hp hq ?_).symm) fun η P => ?_⟩
  · rw [← hl, image_image]
    simp
  · rw [← hu, image_image]
    simp
  · rw [range_comp, ← hqp, range_comp, image_image]
    simp
  · refine (hmap η (P ∘ e.symm)).symm.trans (iff_of_eq (congrArg (IsMapDomain D η) ?_))
    exact funext fun x => congrArg P (e.symm_apply_apply x)

end FurtherNotions.SuturedTransfer

end
