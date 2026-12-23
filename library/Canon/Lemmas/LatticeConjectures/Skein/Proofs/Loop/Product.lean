/-
A product of local relations as a combination of configurations.
-/
import Canon.Lemmas.FusionTheory.Vacuum
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Relation

/-!
# Local relations multiplied over the edges and the vertices

An invariant of graphs with boxes is multilinear in the values in the boxes. When some boxes hold
combinations, the invariant is the sum over all choices, with the products of the coefficients.
For the boxes on the middles of the edges the choices are junctions for all visits of a curve;
for the boxes round the vertices they are local configurations, and those that agree on every
edge are the configurations.

## Main results

* `LatticeConjectures.Skein.map_eq_sum_pi`: some arguments of a multilinear map as combinations.
* `LatticeConjectures.Skein.IsRegionInvariant.map_boxGraph_eq_sum_pi`: the same for graphs with
  boxes.
* `LatticeConjectures.Skein.eq_sum_config`: the expansion over the vertices as a sum over
  configurations.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory RibbonGraphB RibbonSkein Set

namespace LatticeConjectures.Skein

universe u v w

section Multilinear

variable {R : Type*} [CommSemiring R] {ι : Type*} [DecidableEq ι] {Y : ι → Type*}
  [∀ j, AddCommMonoid (Y j)] [∀ j, Module R (Y j)] {Z : Type*} [AddCommMonoid Z] [Module R Z]

/-- **Some arguments as combinations.** If the arguments at the distinct indices `band e` are
combinations, a multilinear map takes the sum over all choices, with the products of the
coefficients. -/
theorem map_eq_sum_pi (Φ : MultilinearMap R Y Z) {E : Type*} [Fintype E] [DecidableEq E]
    {band : E → ι} (hband : Function.Injective band) {A : E → Type*} [∀ e, Fintype (A e)]
    (c : ∀ e, A e → R) (y : ∀ e, A e → Y (band e)) {x : ∀ j, Y j}
    (hx : ∀ e, x (band e) = ∑ a, c e a • y e a) (fill : (∀ e, A e) → ∀ j, Y j)
    (hfill : ∀ k e, fill k (band e) = y e (k e))
    (hoff : ∀ k j, (∀ e, band e ≠ j) → fill k j = x j) :
    Φ x = ∑ k, (∏ e, c e (k e)) • Φ (fill k) := by
  classical
  let glue : (∀ e, Y (band e)) → ∀ j, Y j := fun z j =>
    if h : ∃ e, band e = j then h.choose_spec ▸ z h.choose else x j
  have hg : ∀ z e, glue z (band e) = z e := fun z e => by
    have h : ∃ e', band e' = band e := ⟨e, rfl⟩
    simp only [glue, dif_pos h]
    have key : ∀ (e' : E) (he : band e' = band e), (he ▸ z e' : Y (band e)) = z e := by
      intro e' he
      obtain rfl := hband he
      rfl
    exact key _ h.choose_spec
  have hg' : ∀ z j, (∀ e, band e ≠ j) → glue z j = x j := fun z j hj =>
    dif_neg fun ⟨e, he⟩ => hj e he
  have hext : ∀ z w, (∀ e, w (band e) = z e) → (∀ j, (∀ e, band e ≠ j) → w j = x j) →
      glue z = w := fun z w h1 h2 => funext fun j => by
    by_cases h : ∃ e, band e = j
    · obtain ⟨e, rfl⟩ := h
      rw [hg, h1]
    · have h' : ∀ e, band e ≠ j := fun e he => h ⟨e, he⟩
      rw [hg' z j h', h2 j h']
  have hupd : ∀ [DecidableEq E] z e (a : Y (band e)),
      glue (Function.update z e a) = Function.update (glue z) (band e) a := fun {_} z e a => by
    refine hext _ _ (fun e' => ?_) fun j hj => ?_
    · rcases eq_or_ne e' e with rfl | hne
      · simp
      · rw [Function.update_of_ne (hband.ne hne), Function.update_of_ne hne, hg]
    · rw [Function.update_of_ne (hj e).symm, hg' z j hj]
  let Ψ : MultilinearMap R (fun e => Y (band e)) Z :=
    ⟨fun z => Φ (glue z), fun z e a a' => by simp only [hupd, MultilinearMap.map_update_add],
      fun z e r a => by simp only [hupd, MultilinearMap.map_update_smul]⟩
  calc Φ x = Ψ fun e => ∑ a, c e a • y e a :=
        congrArg Φ (hext _ _ hx fun j _ => rfl).symm
    _ = ∑ k : ∀ e, A e, Ψ fun e => c e (k e) • y e (k e) := Ψ.map_sum _
    _ = ∑ k, (∏ e, c e (k e)) • Φ (fill k) := Finset.sum_congr rfl fun k _ => by
        rw [Ψ.map_smul_univ]
        exact congrArg _ (congrArg Φ (hext _ _ (hfill k) (hoff k)))

end Multilinear

section Boxes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {R : Type*} [CommRing R] [Preadditive C] [Linear R C]
  [MonoidalPreadditive C] [MonoidalLinear R C]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ X H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) N] {o : Manifold.Orientation I N}
  {ψ : ℝ × ℝ × ℝ → N} {U : Set (ℝ × ℝ × ℝ)} {θ : 𝟭 C ≅ 𝟭 C}
  {ι : Type} [Finite ι] {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {A B : ι → FreeMonoidalCategory (C × Bool)} {S : Shape C}
  {hψ : IsSpaceChart o ψ U} {hσ : IsBoxes σ} {hσU : ∀ j, range (σ j) ⊆ U}
  {hS : IsOuter σ (fun j => RibbonDiagramB.boundary (A j))
    (fun j => RibbonDiagramB.boundary (B j)) S}
  {hU : shapePoints S ⊆ U} [DecidableEq ι] {Z : Type*} [AddCommGroup Z] [Module R Z]
  {f : InManifold C o → Z} {W : Set N}

/-- **Some boxes as combinations.** If the values in the boxes `band e` are combinations of the
values of expressions, an invariant of the graph is the sum over all choices. -/
theorem IsRegionInvariant.map_boxGraph_eq_sum_pi (hf : IsRegionInvariant R θ W f)
    (hθ : TensorCat.IsRibbon θ) (hSW : ψ '' shapePoints S ⊆ W)
    (hσW : ∀ j, (ψ ∘ σ j) '' Icc 0 1 ⊆ W) {E : Type*} [Fintype E] [DecidableEq E]
    {band : E → ι} (hband : Function.Injective band) {K : E → Type*} [∀ e, Fintype (K e)]
    (c : ∀ e, K e → R) (D' : ∀ e, K e → RibbonDiagramB C (A (band e)) (B (band e)))
    (D : ∀ j, RibbonDiagramB C (A j) (B j))
    (hD : ∀ e, RibbonDiagramB.eval θ (D (band e)) =
      ∑ a, c e a • RibbonDiagramB.eval θ (D' e a))
    (fill : (∀ e, K e) → ∀ j, RibbonDiagramB C (A j) (B j))
    (hfill : ∀ k e, fill k (band e) = D' e (k e))
    (hoff : ∀ k j, (∀ e, band e ≠ j) → fill k j = D j) :
    f (boxGraph hψ hσ hσU hS hU D) =
      ∑ k, (∏ e, c e (k e)) • f (boxGraph hψ hσ hσU hS hU (fill k)) := by
  cases nonempty_fintype ι
  obtain ⟨Φ, hΦ⟩ := hf.exists_multilinearMap (hψ := hψ) (hσ := hσ) (hσN := hσU) (hS := hS)
    (hN := hU) hθ hSW hσW
  simp only [hΦ]
  exact map_eq_sum_pi Φ hband c (fun e a => RibbonDiagramB.eval θ (D' e a)) hD
    (fun k j => RibbonDiagramB.eval θ (fill k j)) (fun k e => by rw [hfill])
    fun k j hj => by rw [hoff k j hj]

end Boxes

section Configurations

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {D : Type u} [Fintype D]
  [DecidableEq D] {V E F : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {dir : E → D} {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
  {κ : Type*} [Fintype κ]

/-- **The expansion over the vertices.** Let `z` be a weighted sum of values `y k`, each of
which is a sum over families of local configurations with products of coefficients over the
vertices. If weight times product vanishes on families that disagree on an edge and the term of a
configuration is its state, then `z` is the combination of the states with the sums of weight
times product as coefficients. -/
theorem eq_sum_config (hdir : Γ.IsBranching dir) (W : κ → ℂ)
    (τ : κ → ∀ v, T.LocalConfig Γ v → ℂ) (y : κ → Z)
    (G : κ → (∀ v, T.LocalConfig Γ v) → Z)
    (state : ((x : E ⊕ V) → T.SiteBasis Γ x) → Z) {z : Z} (hz : z = ∑ k, W k • y k)
    (hy : ∀ k, W k ≠ 0 → y k = ∑ ℓ, (∏ v, τ k v (ℓ v)) • G k ℓ)
    (hagree : ∀ k (ℓ : ∀ v, T.LocalConfig Γ v), W k * ∏ v, τ k v (ℓ v) ≠ 0 →
      ∀ d, (ℓ (Γ.vert (dir (Γ.edge d)))).1 ⟨dir (Γ.edge d), rfl⟩ =
        (ℓ (Γ.vert d)).1 ⟨d, rfl⟩)
    (hstate : ∀ k c, W k * ∏ v, τ k v (localConfig Γ dir c v) ≠ 0 →
      G k (fun v => localConfig Γ dir c v) = state c) :
    z = ∑ c, (∑ k, W k * ∏ v, τ k v (localConfig Γ dir c v)) • state c := by
  simp only [Finset.sum_smul]
  rw [hz, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hW : W k = 0
  · simp [hW]
  rw [hy k hW, Finset.smul_sum]
  simp only [smul_smul]
  refine ((sum_config_eq_sum_localConfig hdir T.dual_dual
    (fun ℓ => (W k * ∏ v, τ k v (ℓ v)) • G k ℓ) ?_).symm).trans
      (Finset.sum_congr rfl fun c _ => ?_)
  · rintro ℓ ⟨d, hd⟩
    by_contra h
    exact hd (hagree k ℓ (fun h0 => h (by rw [h0, zero_smul])) d)
  · dsimp only
    by_cases h0 : W k * ∏ v, τ k v (localConfig Γ dir c v) = 0
    · rw [h0, zero_smul, zero_smul]
    · rw [hstate k c h0]

end Configurations

end LatticeConjectures.Skein
