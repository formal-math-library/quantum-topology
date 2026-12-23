/-
Sums over stable graphs with any series at the legs and at the edges.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Integral
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Action

/-!
# Graph sums

An element `g · exp V` of the group `Sp⁺` of the source acts on a family of classes by a sum over
stable graphs, with `L = g⁻¹` at the legs and `E = -V` at the edges.  An `R`-matrix is one such
element.

Route: as for an `R`-matrix, by multilinearity at every vertex and recursion on the edges.

## Main definitions

* `FurtherNotions.GiventalAction.IsGraphSum`: a family is the sum over stable graphs.

## Main results

* `FurtherNotions.GiventalAction.isGraphSum_iff`: the sum by recursion on the edges.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass StableMappingClass.Moduli Finset
open StableMappingClass.Recon TensorProduct

noncomputable section

namespace FurtherNotions.GiventalAction

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  (L : ℕ → Module.End ℂ V) (E : ℕ → ℕ → V ⊗[ℂ] V) {r r' : ℕ}

/-- The class of a stable graph `Γ` before push-forward: `Θ` at the vertices, `L(ψ)v` at the legs
and `E(ψ', ψ'')` at the edges, expanded in a basis `b`. -/
def graphClass (b : Module.Basis (Fin r) ℂ V) (Θ : M.ClassFamily V) {g n : ℕ}
    (Γ : StableGraph g n) (v : Fin n → V) :
    ComplexCohomology (∀ w, M.space (Γ.genus w) (Γ.valence w)) :=
  ∑ k : Γ.Slot → Fin (3 * g + n - 2), ∑ i : Fin Γ.numEdges × Bool → Fin r,
    (∏ e, (b.tensorProduct b).repr (E (k (.inr (e, false))) (k (.inr (e, true))))
        (i (e, false), i (e, true))) •
      (List.ofFn fun w => ComplexCohomology.pullback
        ⟨fun x : ∀ w, M.space (Γ.genus w) (Γ.valence w) => x w, continuous_apply w⟩
        (Θ (Γ.genus w) (Γ.valence w)
            (fun a => Sum.elim (fun l => L (k (.inl l)) (v l)) (fun h => b (i h)) (Γ.slot w a)) *
          (List.ofFn fun a : Fin (Γ.valence w) => M.psiClass a ^ (k (Γ.slot w a) : ℕ)).prod)).prod

/-- The family `Ω` **is the graph sum** of `Θ` with the series `L` at the legs and `E` at the
edges: the sum over stable graphs of `|Aut Γ|⁻¹ ξ_{Γ*}` of their classes. -/
def IsGraphSum (Θ Ω : M.ClassFamily V) : Prop :=
  ∀ (g n : ℕ), 2 < 2 * g + n → ∀ (v : Fin n → V) (r : ℕ) (b : Module.Basis (Fin r) ℂ V),
    ∃ β : StableGraph g n → ComplexCohomology (M.space g n),
      (∀ Γ : StableGraph g n, IsPushforward (M.glueGraph Γ)
        (M.productIntegral Γ.genus Γ.valence) (M.integral g n) (graphClass L E b Θ Γ v) (β Γ)) ∧
      Ω g n v = ∑ Γ : StableGraph g n, (Γ.weight : ℂ) • β Γ

/-- The numbers of the edges in a basis. -/
def edgeNumbers (b : Module.Basis (Fin r) ℂ V) (x y : ℕ × Fin r) : ℂ :=
  (b.tensorProduct b).repr (E x.1 y.1) (x.2, y.2)

/-- The numbers of the legs: the coordinates of `L(z)v`. -/
def legNumbers (b : Module.Basis (Fin r) ℂ V) {n : ℕ} (v : Fin n → V) (p : Fin n → ℕ × Fin r) : ℂ :=
  ∏ a, b.repr (L (p a).1 (v a)) (p a).2

/-- One more leg. -/
theorem legNumbers_snoc (b : Module.Basis (Fin r) ℂ V) {n : ℕ} (v : Fin n → V) (u : V)
    (p : Fin n → ℕ × Fin r) (x : ℕ × Fin r) :
    legNumbers L b (Fin.snoc v u) (Fin.snoc p x) =
      legNumbers L b v p * b.repr (L x.1 u) x.2 := by
  simp [legNumbers, Fin.prod_univ_castSucc]

variable {E} in
/-- The numbers of a symmetric series are symmetric. -/
theorem edgeNumbers_comm (hE : ∀ a c, TensorProduct.comm ℂ V V (E a c) = E c a)
    (b : Module.Basis (Fin r) ℂ V) (x y : ℕ × Fin r) :
    edgeNumbers E b x y = edgeNumbers E b y x := by
  rw [edgeNumbers, edgeNumbers, ← hE x.1 y.1]
  induction E x.1 y.1 with
  | zero => simp
  | tmul u w => simp [mul_comm]
  | add s t hs ht => simp only [map_add, Finsupp.add_apply, hs, ht]

variable (W : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)))
  {Θ : M.ClassFamily V} (hW : ∀ g n, 2 < 2 * g + n → ∀ v, Θ g n v = W g n v)

include hW in
/-- **The class of a graph in coloured terms**, for the edges written in any basis. -/
theorem graphClass_eq (b : Module.Basis (Fin r) ℂ V) (b' : Module.Basis (Fin r') ℂ V) {g n : ℕ}
    (Γ : StableGraph g n) (v : Fin n → V) :
    graphClass L E b Θ Γ v =
      ∑ p ∈ Fintype.piFinset fun _ => nodeIndex g n r', legNumbers L b' v p •
        colouredTerm (vertexCoeff M W b') (edgeNumbers E b') Γ (nodeIndex g n r') p := by
  classical
  let c : (Γ.Slot → Fin (3 * g + n - 2)) → (Γ.Slot → Fin r') →
      ComplexCohomology (∀ w, M.space (Γ.genus w) (Γ.valence w)) := fun k j =>
    colouredClass (vertexCoeff M W b') Γ fun s => ((k s : ℕ), j s)
  let P : (Γ.Slot → Fin (3 * g + n - 2)) → (Γ.Slot → Fin r') → ℂ := fun k j =>
    (∏ e, edgeNumbers E b' ((k (.inr (e, false)) : ℕ), j (.inr (e, false)))
      ((k (.inr (e, true)) : ℕ), j (.inr (e, true)))) *
      legNumbers L b' v fun l => ((k (.inl l) : ℕ), j (.inl l))
  have h1 : graphClass L E b Θ Γ v = ∑ k, ∑ j, P k j • c k j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    calc _ = ∑ i : Fin Γ.numEdges × Bool → Fin r,
          (∏ e, edgeNumbers E b ((k (.inr (e, false)) : ℕ), i (e, false))
            ((k (.inr (e, true)) : ℕ), i (e, true))) • ∑ j, (∏ s, b'.repr (Sum.elim
              (fun l => L (k (.inl l)) (v l)) (fun h => b (i h)) s) (j s)) • c k j := by
          refine Finset.sum_congr rfl fun i _ => congrArg₂ (· • ·) rfl ?_
          rw [← colouredClass_vectorCoeff W b' Γ (fun s => (k s : ℕ))]
          refine congrArg List.prod (congrArg List.ofFn (funext fun w => congrArg _ ?_))
          rw [hW _ _ (Γ.two_lt_valence w)]
          rfl
      _ = _ := by
          simp only [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_smul]
          refine congrArg (· • c k j) ?_
          simp only [P, edgeNumbers, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, legNumbers]
          rw [← sum_edges b b' (fun e => E (k (.inr (e, false)))
            (k (.inr (e, true)))) fun h => j (.inr h), Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => (mul_left_comm _ _ _).trans (mul_comm _ _)
  rw [h1]
  simp only [colouredTerm, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun kj _ => ⟨fun l => ((kj.1 (.inl l) : ℕ), kj.2 (.inl l)),
      fun s => ((kj.1 s : ℕ), kj.2 s)⟩)
    (fun F hF => (fun s => ⟨(F.2 s).1, ?_⟩, fun s => (F.2 s).2)) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_sigma, Fintype.mem_piFinset, mem_colourings, nodeIndex, mem_product,
      mem_range, mem_univ, and_true] at hF
    rcases s with l | x
    · rw [hF.2.1 l]
      exact hF.1 l
    · exact hF.2.2 x
  · intro kj _
    simp only [mem_sigma, Fintype.mem_piFinset, mem_colourings, nodeIndex, mem_product,
      mem_range, mem_univ, and_true]
    exact ⟨fun l => (kj.1 _).isLt, fun l => trivial, fun h => (kj.1 _).isLt⟩
  · intro F hF
    exact Finset.mem_product.2 ⟨mem_univ _, mem_univ _⟩
  · intro kj _
    rfl
  · rintro ⟨p, f⟩ hF
    simp only [mem_sigma, mem_colourings] at hF
    exact Sigma.ext (funext fun l => hF.2.1 l) (heq_of_eq rfl)
  · intro kj _
    exact congrArg (· • _) (mul_comm _ _)

/-- The sum over the numbers of edges. -/
def edgeSum (b : Module.Basis (Fin r) ℂ V) (g n : ℕ) (v : Fin n → V) :
    ComplexCohomology (M.space g n) :=
  ∑ N ∈ range (3 * g + n - 2), ∑ p ∈ Fintype.piFinset fun _ => nodeIndex g n r,
    legNumbers L b v p • graphCoeff M (edgeNumbers E b) (vertexCoeff M W b) N g n p

variable (hM : M.IsDeligneMumford) (hWeven : ∀ g m, 2 < 2 * g + m → ∀ v, IsEvenClass (W g m v))
  (hWrel : ∀ g m, 2 < 2 * g + m → ∀ (σ : Equiv.Perm (Fin m)) v,
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (W g m v) = W g m (v ∘ σ))

include hW hM hWeven hWrel

/-- Push-forwards of the classes of the graphs sum to the sum by recursion. -/
theorem sum_weight_smul_eq_edgeSum (b : Module.Basis (Fin r) ℂ V) (b' : Module.Basis (Fin r') ℂ V)
    {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V)
    (β : StableGraph g n → ComplexCohomology (M.space g n))
    (hβ : ∀ Γ : StableGraph g n, IsPushforward (M.glueGraph Γ)
      (M.productIntegral Γ.genus Γ.valence) (M.integral g n) (graphClass L E b Θ Γ v) (β Γ)) :
    ∑ Γ : StableGraph g n, (Γ.weight : ℂ) • β Γ = edgeSum L E W b' g n v := by
  classical
  have H := intersectionFacts_of_isDeligneMumford hM
  have G := graphGlueFacts_of_isDeligneMumford hM
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  choose bs hbs using fun (Γ : StableGraph g n) (p : Fin n → ℕ × Fin r') =>
    G.exists_isPushforward g n Γ
      (colouredTerm (vertexCoeff M W b') (edgeNumbers E b') Γ (nodeIndex g n r') p)
  have hΓ : ∀ Γ : StableGraph g n, β Γ =
      ∑ p ∈ Fintype.piFinset fun _ => nodeIndex g n r', legNumbers L b' v p • bs Γ p := fun Γ => by
    have h1 := hβ Γ
    rw [graphClass_eq L E W hW b b'] at h1
    exact IsPushforward.unique (H.eq_zero_of_integral_mul g n h) h1
      (IsPushforward.sum fun p _ => IsPushforward.smul _ (hbs Γ p))
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range (3 * g + n - 2))
    (g := fun Γ : StableGraph g n => Γ.numEdges)
    fun Γ _ => mem_range.2 (by have := Γ.bounds; omega)]
  refine Finset.sum_congr rfl fun N _ => ?_
  simp only [hΓ, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [graphCoeff_eq_sum H G (isColouredFamily_vertexCoeff W hψ hWeven hWrel b')
    (fun g m h q a ha => vertexCoeff_eq_zero W H b' h q a ha) _ N g n h _ Finset.Subset.rfl p
    (fun Γ => bs Γ p) fun Γ _ => hbs Γ p, Finset.smul_sum]
  exact Finset.sum_congr rfl fun Γ _ => smul_comm _ _ _

/-- **A graph sum is the sum over numbers of edges**, in any one basis. -/
theorem isGraphSum_iff (b : Module.Basis (Fin r) ℂ V) (Ω : M.ClassFamily V) :
    IsGraphSum L E Θ Ω ↔ ∀ g n, 2 < 2 * g + n → ∀ v, Ω g n v = edgeSum L E W b g n v := by
  refine ⟨fun hΩ g n h v => ?_, fun hΩ g n h v r₁ b₁ => ?_⟩
  · obtain ⟨β, hβ, hv⟩ := hΩ g n h v _ b
    rw [hv, sum_weight_smul_eq_edgeSum L E W hW hM hWeven hWrel b b h v β hβ]
  · choose β hβ using fun Γ : StableGraph g n => (graphGlueFacts_of_isDeligneMumford
      hM).exists_isPushforward g n Γ (graphClass L E b₁ Θ Γ v)
    exact ⟨β, hβ, (hΩ g n h v).trans
      (sum_weight_smul_eq_edgeSum L E W hW hM hWeven hWrel b₁ b h v β hβ).symm⟩

end FurtherNotions.GiventalAction
