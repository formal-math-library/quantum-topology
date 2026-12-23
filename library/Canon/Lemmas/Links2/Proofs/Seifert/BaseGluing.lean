/-
The bases of Seifert decompositions, glued from a sphere and tori, as official surfaces.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Transport
import Canon.Bridge.Proofs.Surface.CutSystem.Transport.Basic
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.BaseEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.BaseProduct

/-!
# The base of a Seifert decomposition

The proofs glue the base of a Seifert decomposition from the sphere less `g` open discs and `g`
copies of the torus less an open disc, and mark `m` further discs of the sphere.  The result is the
official closed surface of genus `g`, and every closed surface of genus `g` is glued in this way.

## Main results

* `Published2.Links.Seifert.exists_isBaseGluing_iff`: a space is glued in this way exactly when it
  has type `(g, 0, 0)`.
* `Published2.Links.Seifert.isOfType_compl_of_isBaseGluing`: without the marked open discs it has
  type `(g, m, 0)`.
-/

open Set Metric Topology Sum Function
open Canon (IsBaseGluing Torus blocksComplement isCompact_blocksComplement IsPositiveDiscChart)

namespace Published2.Links.Seifert

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {m g : ℕ}
  {y : Fin m ⊕ Fin g → ℂ} {ρ : ℝ} {d : ℂ → Torus} {c : Fin m → ℂ → S} {e : OnePoint ℂ → S}
  {f : Fin g → Torus → S} {c' : Fin m → ℂ → S'} {e' : OnePoint ℂ → S'} {f' : Fin g → Torus → S'}

/-- A homeomorphism carries a gluing to a gluing. -/
theorem isBaseGluing_comp (h : IsBaseGluing y ρ d c e f) (φ : S ≃ₜ S') :
    IsBaseGluing y ρ d (fun i => φ ∘ c i) (φ ∘ e) fun k => φ ∘ f k where
  continuousOn := φ.continuous.comp_continuousOn h.continuousOn
  injOn := φ.injective.comp_injOn h.injOn
  continuousOn_torus k := φ.continuous.comp_continuousOn (h.continuousOn_torus k)
  injOn_torus k := φ.injective.comp_injOn (h.injOn_torus k)
  rim k z := congrArg φ (h.rim k z)
  apply_disc i x hx := congrArg φ (h.apply_disc i x hx)
  cover := by
    simp only [image_comp, ← image_iUnion, ← image_union, h.cover, image_univ, φ.range_coe]
  meet k p hp t ht hpt := h.meet k p hp t ht (φ.injective hpt)
  disjoint k l hkl := by
    simp only [image_comp]
    exact (disjoint_image_iff φ.injective).2 (h.disjoint hkl)

/-- The part of the torus without an open disc is closed. -/
theorem isClosed_compl_disc (hdc : ContinuousOn d (closedBall 0 2))
    (hdi : InjOn d (closedBall 0 2)) : IsClosed (d '' ball 0 1)ᶜ := by
  have h12 : ball (0 : ℂ) 1 ⊆ closedBall 0 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)
  exact (Canon.isOpen_image_of_planeCharts Canon.hasPlaneCharts_plane
    (Canon.hasPlaneCharts_of_manifoldInterior_eq_univ
      Canon.isClosedTopologicalManifold_circle_prod.interior_eq_univ) isOpen_ball (hdc.mono h12)
      (hdi.mono h12)).isClosed_compl

variable (y ρ d) in
/-- The sphere and the tori without the discs along which they are glued. -/
def pieces : Set (OnePoint ℂ ⊕ Fin g × Torus) :=
  inl '' blocksComplement (y ∘ inr) ρ ∪ inr '' (univ ×ˢ (d '' ball 0 1)ᶜ)

/-- The pieces cover the space glued from them. -/
theorem image_pieces (h : IsBaseGluing y ρ d c e f) :
    (Sum.elim e fun x => f x.1 x.2) '' pieces y ρ d = univ := by
  rw [← h.cover, pieces, image_union, image_image, image_image]
  refine congrArg₂ _ rfl (Set.ext fun s => ?_)
  simp only [mem_image, mem_iUnion, mem_prod, mem_univ, true_and, Prod.exists, elim_inr]

/-- The pieces are compact. -/
theorem isCompact_pieces (hT : IsClosed (d '' ball 0 1)ᶜ) : IsCompact (pieces y ρ d) :=
  ((isCompact_blocksComplement _ ρ).image continuous_inl).union
    ((isCompact_univ.prod hT.isCompact).image continuous_inr)

/-- The map of a gluing is continuous on the pieces. -/
theorem continuousOn_pieces (hT : IsClosed (d '' ball 0 1)ᶜ) (h : IsBaseGluing y ρ d c e f) :
    ContinuousOn (Sum.elim e fun x => f x.1 x.2) (pieces y ρ d) := by
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (IsClosedEmbedding.inl.isClosedMap _ (isCompact_blocksComplement _ ρ).isClosed)
    (IsClosedEmbedding.inr.isClosedMap _ (isClosed_univ.prod hT))
  · exact IsOpenEmbedding.inl.isInducing.continuousOn_image_iff.2 h.continuousOn
  · exact IsOpenEmbedding.inr.isInducing.continuousOn_image_iff.2
      (continuousOn_prod_of_discrete_left.2 fun k => (h.continuousOn_torus k).mono fun t ht => ht.2)

/-- A gluing identifies no two points of the tori. -/
theorem torus_eq_iff (h : IsBaseGluing y ρ d c e f) {k l : Fin g} {t s : Torus}
    (ht : t ∈ (d '' ball 0 1)ᶜ) (hs : s ∈ (d '' ball 0 1)ᶜ) : f k t = f l s ↔ k = l ∧ t = s := by
  refine ⟨fun hts => ?_, fun hts => by rw [hts.1, hts.2]⟩
  obtain rfl : k = l := by
    by_contra hkl
    exact disjoint_left.1 (h.disjoint hkl) (mem_image_of_mem _ ht) (hts ▸ mem_image_of_mem _ hs)
  exact ⟨rfl, h.injOn_torus k ht hs hts⟩

section

variable (hρ : 0 < ρ) (hy : Pairwise fun a b => Disjoint (closedBall (y a) ρ) (closedBall (y b) ρ))

include hρ hy

/-- The marked discs lie in the part of the sphere that is glued. -/
theorem coe_mem_blocksComplement (i : Fin m) {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1) :
    ((y (inl i) + ρ * x : ℂ) : OnePoint ℂ) ∈ blocksComplement (y ∘ inr) ρ := by
  intro hm
  obtain ⟨k, v, hv, ev⟩ := mem_iUnion.1 hm
  obtain rfl := OnePoint.coe_injective ev
  refine disjoint_left.1 (hy (inl_ne_inr (a := i) (b := k))) ?_ (ball_subset_closedBall hv)
  rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hρ.le]
  exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 hx)

/-- A gluing identifies a point of the sphere with one of a torus exactly along the rims. -/
theorem apply_eq_apply_iff (h : IsBaseGluing y ρ d c e f) {k : Fin g} {p : OnePoint ℂ}
    (hp : p ∈ blocksComplement (y ∘ inr) ρ) {t : Torus} (ht : t ∈ (d '' ball 0 1)ᶜ) :
    e p = f k t ↔ ∃ z : Circle, t = d z ∧ p = ↑(y (inr k) + ρ * z) := by
  constructor
  · intro hpt
    obtain ⟨z, hz, rfl⟩ := h.meet k p hp t ht hpt
    refine ⟨⟨z, hz⟩, rfl, h.injOn hp ?_ (hpt.trans (h.rim k ⟨z, hz⟩))⟩
    exact Canon.mem_blocksComplement_of_rim hρ (fun a b hab => hy (inr_injective.ne hab)) k ⟨z, hz⟩
  · rintro ⟨z, rfl, rfl⟩
    exact (h.rim k z).symm

/-- Two gluings along the same discs identify the same points. -/
theorem elim_eq_elim_iff (h : IsBaseGluing y ρ d c e f) (h' : IsBaseGluing y ρ d c' e' f')
    {p q : OnePoint ℂ ⊕ Fin g × Torus} (hp : p ∈ pieces y ρ d) (hq : q ∈ pieces y ρ d) :
    (Sum.elim e fun x => f x.1 x.2) p = (Sum.elim e fun x => f x.1 x.2) q ↔
      (Sum.elim e' fun x => f' x.1 x.2) p = (Sum.elim e' fun x => f' x.1 x.2) q := by
  rcases hp with ⟨p, hp, rfl⟩ | ⟨⟨k, t⟩, ⟨-, ht⟩, rfl⟩ <;>
    rcases hq with ⟨q, hq, rfl⟩ | ⟨⟨l, s⟩, ⟨-, hs⟩, rfl⟩
  · exact (h.injOn.eq_iff hp hq).trans (h'.injOn.eq_iff hp hq).symm
  · exact (apply_eq_apply_iff hρ hy h hp hs).trans (apply_eq_apply_iff hρ hy h' hp hs).symm
  · exact eq_comm.trans ((apply_eq_apply_iff hρ hy h hq ht).trans
      ((apply_eq_apply_iff hρ hy h' hq ht).symm.trans eq_comm))
  · exact (torus_eq_iff h ht hs).trans (torus_eq_iff h' ht hs).symm

/-- Two spaces glued in the same way are homeomorphic, with their marked discs. -/
theorem exists_homeomorph_of_isBaseGluing [T2Space S] [T2Space S']
    (hdc : ContinuousOn d (closedBall 0 2)) (hdi : InjOn d (closedBall 0 2))
    (h : IsBaseGluing y ρ d c e f) (h' : IsBaseGluing y ρ d c' e' f') :
    ∃ φ : S ≃ₜ S', ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1, φ (c i x) = c' i x := by
  have hT := isClosed_compl_disc hdc hdi
  obtain ⟨φ, hφ⟩ := Canon.exists_homeomorph_image_of_fibres (isCompact_pieces hT)
    (continuousOn_pieces hT h) (continuousOn_pieces hT h')
    fun p hp q hq => elim_eq_elim_iff hρ hy h h' hp hq
  refine ⟨(Homeomorph.Set.univ S).symm.trans ((Homeomorph.setCongr (image_pieces h).symm).trans
      (φ.trans ((Homeomorph.setCongr (image_pieces h')).trans (Homeomorph.Set.univ S')))),
      fun i x hx => ?_⟩
  rw [← h'.apply_disc i x hx]
  refine Eq.trans ?_ (hφ (inl ↑(y (inl i) + ρ * x))
    (.inl ⟨_, coe_mem_blocksComplement hρ hy i hx, rfl⟩))
  exact congrArg (fun s => (φ s : S')) (Subtype.ext (h.apply_disc i x hx).symm)

end

/-- A closed surface contains `m` disjoint positive discs. -/
theorem exists_discs (B : Canon.ClosedOrientedManifold 2) [T2Space B.carrier] (x : B.carrier)
    (m : ℕ) : ∃ c : Fin m → ℂ → B.carrier, (∀ i, IsPositiveDiscChart B (c i)) ∧
      Pairwise fun i j => Disjoint (range (c i)) (range (c j)) := by
  obtain ⟨c, hc, -⟩ := Canon.exists_isPositiveDiscChart B x Filter.univ_mem
  obtain ⟨U, hU, hd⟩ := (finite_range fun i : Fin m => c ((i : ℕ) : ℂ)).t2_separation
  choose c' hc' h0 hr using fun i : Fin m =>
    Canon.exists_isPositiveDiscChart B (c ((i : ℕ) : ℂ)) ((hU _).2.mem_nhds (hU _).1)
  refine ⟨c', hc', fun i j hij => (hd (mem_range_self i) (mem_range_self j) fun h => hij ?_).mono
    (hr i) (hr j)⟩
  exact Fin.ext (Nat.cast_injective (hc.injective h))

variable (hρ : 0 < ρ) (hy : Pairwise fun a b => Disjoint (closedBall (y a) ρ) (closedBall (y b) ρ))
  (hdc : ContinuousOn d (closedBall 0 2)) (hdi : InjOn d (closedBall 0 2))

include hρ hy hdc hdi

/-- The standard surface is glued in this way, with disjoint discs as the marked ones. -/
theorem exists_isBaseGluing_standard :
    ∃ (c : Fin m → ℂ → (Canon.StandardCollar.surface g).carrier) (e : _) (f : _),
      (∀ i, IsPositiveDiscChart _ (c i)) ∧
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) ∧ IsBaseGluing y ρ d c e f := by
  have : Nonempty (Canon.StandardCollar.surface g).carrier :=
    (inferInstance : ConnectedSpace (Canon.HandlebodyProfile.Surface g)).toNonempty
  obtain ⟨c, hc, hcd⟩ := exists_discs (Canon.StandardCollar.surface g) (Classical.arbitrary _) m
  obtain ⟨e, f, hec, hei, hf, hrim, hdisc, hcov, hmeet, hdj⟩ :=
    Canon.exists_baseEmbedding (y ∘ finSumFinEquiv.symm) hρ
      (fun i j hij => hy (finSumFinEquiv.symm.injective.ne hij)) hdc hdi hc hcd
  simp only [comp_apply, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd]
    at hec hei hrim hdisc hcov hmeet
  exact ⟨c, e, f, hc, hcd, hec, hei, fun k => (hf k).1, fun k => (hf k).2, hrim, hdisc, hcov, hmeet,
    hdj⟩

/-- **The bases of Seifert decompositions are the official surfaces.** Let the discs of radius `ρ`
around the points `y` be disjoint, and let `d` embed a disc of radius `2` in the torus.  A Hausdorff
space is glued from the sphere and `g` tori along these discs exactly when it is a closed orientable
surface of genus `g`. -/
theorem exists_isBaseGluing_iff [T2Space S] :
    (∃ c e f, IsBaseGluing y ρ d (S := S) c e f) ↔ Surface.IsOfType S g 0 0 := by
  obtain ⟨c', e', f', -, -, h'⟩ := exists_isBaseGluing_standard hρ hy hdc hdi
  constructor
  · rintro ⟨c, e, f, h⟩
    obtain ⟨φ, -⟩ := exists_homeomorph_of_isBaseGluing hρ hy hdc hdi h h'
    obtain ⟨ψ⟩ := Surface.nonempty_homeomorph_closedModel_standard g
    exact Surface.isOfType_of_homeomorph_standard (φ.trans ψ)
  · intro hS
    obtain ⟨φ⟩ := hS.nonempty_homeomorph_standardCollar
    exact ⟨_, _, _, isBaseGluing_comp h' φ⟩

/-- A space glued in this way is a surface of genus `g` with `m` boundary circles when the `m`
marked open discs are removed. -/
theorem isOfType_compl_of_isBaseGluing [T2Space S] (h : IsBaseGluing y ρ d c e f) :
    Surface.IsOfType ↥(⋃ i, c i '' ball 0 1)ᶜ g m 0 := by
  obtain ⟨c', e', f', hc, hd, h'⟩ := exists_isBaseGluing_standard hρ hy hdc hdi
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_isBaseGluing hρ hy hdc hdi h h'
  obtain ⟨ψ⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  let ι := Complex.orthonormalBasisOneI.repr.symm
  have hι i : (fun v => ψ (c' i (ι v))) '' ball 0 1 = φ.trans ψ '' (c i '' ball 0 1) := by
    rw [image_image, ← image_image (fun x => ψ (c' i x)) ι, ι.image_ball, map_zero]
    exact image_congr fun x hx => congrArg ψ (hφ i x (ball_subset_closedBall hx)).symm
  refine ⟨fun i v => ψ (c' i (ι v)), ∅, fun i => ψ.isOpenEmbedding.comp
    ((hc i).isOpenEmbedding.comp ι.toHomeomorph.isOpenEmbedding), fun i j hij => ?_, by simp, rfl,
    ⟨((φ.trans ψ).image _).trans (Homeomorph.setCongr ?_)⟩⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, -, rfl⟩ ⟨w, -, hw⟩
    exact disjoint_left.1 (hd hij) (mem_range_self _) ⟨_, ψ.injective hw⟩
  · simp only [hι, Finset.coe_empty, union_empty, image_compl_eq (φ.trans ψ).bijective,
      image_iUnion]

end Published2.Links.Seifert
