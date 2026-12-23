/-
Heights grow over the pieces of a surface homeomorphism in normal form.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.CutCircles
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.PeriodicPiece
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.PieceGrowth
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.PieceModel
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.SetupCover
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.Simplex
import Canon.Lemmas.Surface.CompletionPieces

/-!
# Growth over the pieces

The fibre of an integral class over a fibred face is cut into pieces, and a power of the monodromy
acts on a piece with finite order or as a stretched map.  Then the heights of every class over the
face grow along the orbits of the lifted monodromy that start over the piece.

## Main results

* `FurtherTheorems.FibredClass.IsHeight.exists_forall_add_le_of_sum`: the heights of a combination of
  classes grow if those of one class do and those of the others do not fall behind.
* `FurtherTheorems.FibredClass.exists_forall_add_le_of_pow_eq_one`: growth over a piece where a power
  of the monodromy has finite order.
* `FurtherTheorems.FibredClass.exists_forall_add_le_of_isPieceModel`: growth over every piece.
-/

open Set Function Topology Surface Manifold3
open scoped Manifold ContDiff NNReal Real
open Homeomorph (IsotopicThrough)

namespace FurtherTheorems.FibredClass

section Sum

variable {N Y : Type*} [TopologicalSpace N] [TopologicalSpace Y] {x₀ : N} {p : C(Y, N)}
  {v φ : RealFirstCohomology N x₀} {ι : Type*} {β : ι → RealFirstCohomology N x₀} {h L : Y → ℝ}
  {b : ι → Y → ℝ}

/-- A sum of heights is a height for the sum of the classes. -/
theorem IsHeight.sum (s : Finset ι) (hb : ∀ j, IsHeight p (β j) (b j)) :
    IsHeight p (∑ j ∈ s, β j) fun y => ∑ j ∈ s, b j y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using continuous_const, fun _ _ _ _ => by simp⟩
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using (hb j).add ih

/-- **Growth from integral classes.**  The heights of `φ` rise by one in each step of `P`, and those
of the classes `β j` do not fall behind.  Then the heights of a combination of these classes grow at
the rate of `φ`. -/
theorem IsHeight.exists_forall_add_le_of_sum [CompactSpace N] [PathConnectedSpace N]
    [PathConnectedSpace Y] (hp : Topology.IsQuotientMap p) [Fintype ι] {ε : ℝ} {c : ι → ℝ}
    (hc : ∀ j, 0 ≤ c j) (hv : v = ε • φ + ∑ j, c j • β j) (hh : IsHeight p v h)
    (hL : IsHeight p φ L) (hb : ∀ j, IsHeight p (β j) (b j)) {E : Type*} {i : E → Y} {P : E → E}
    (hLP : ∀ e, L (i (P e)) = L (i e) + 1) {A : Set E}
    (hA : ∀ j, ∃ C, ∀ e ∈ A, ∀ n : ℕ, b j (i e) ≤ b j (i (P^[n] e)) + C) :
    ∃ C, ∀ e ∈ A, ∀ n : ℕ, h (i e) + ε * n ≤ h (i (P^[n] e)) + C := by
  choose C hC using hA
  have hH : IsHeight p v fun y => ε * L y + ∑ j, c j * b j y :=
    hv ▸ (hL.smul ε).add (.sum _ fun j => (hb j).smul (c j))
  obtain ⟨u, hu⟩ := hh.exists_sub_eq hp hH
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn u.continuous.continuousOn
  have hLn : ∀ (n : ℕ) e, L (i (P^[n] e)) = L (i e) + n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro e; rw [Function.iterate_succ_apply, ih, hLP]; push_cast; ring
  refine ⟨∑ j, c j * C j + 2 * D, fun e he n => ?_⟩
  have h1 : ∑ j, c j * b j (i e) ≤ ∑ j, c j * b j (i (P^[n] e)) + ∑ j, c j * C j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hC j e he n) (hc j)
  have h2 := abs_le.1 ((hD (p (i e)) trivial).trans_eq' (congrArg norm (hu (i e))).symm)
  have h3 := abs_le.1 ((hD (p (i (P^[n] e))) trivial).trans_eq' (congrArg norm (hu _)).symm)
  rw [hLn] at h3
  linarith

end Sum

/-- An estimate over a set of the base holds over its closure. -/
theorem forall_le_of_closure {E S : Type*} [TopologicalSpace E] [TopologicalSpace S] {q : E → S}
    (hq : IsOpenMap q) {A : Set S} {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ e, q e ∈ A → f e ≤ g e) {e : E} (he : q e ∈ closure A) : f e ≤ g e :=
  closure_minimal (fun e he => h e he) (isClosed_le hf hg)
    (hq.preimage_closure_subset_closure_preimage he)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] {x₀ : N}
  {nrm : Seminorm ℝ (RealFirstCohomology N x₀)} {F : Set (RealFirstCohomology N x₀)}
  {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {v : RealFirstCohomology N x₀}
  {Γ Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
  [Group Γ] [MulAction Γ Y] {p : C(Y, N)} {L h : Y → ℝ}
  {E S : Type} [TopologicalSpace E] [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [MulAction Γ E] {q : E → S} {i : E → Y} {P : E → E}
  {S' T κ : Type} [TopologicalSpace S'] [TopologicalSpace T] [CompactSpace T] [TopologicalSpace κ]
  {j : S' → T} {c : κ × Circle × ℝ≥0 → T} {e : T → S}

/-- **Growth over a piece of finite order.**  Let a power of a homeomorphism of the fibre act on a
compact piece with finite order, and let `P` lift the homeomorphism to the integer levels.  Then the
heights of the classes over the face grow along the orbits of `P` that start over the piece. -/
theorem exists_forall_add_le_of_pow_eq_one (hF : IsFibredFace nrm F)
    (hφ : realClass φ ∈ Seminorm.openConeOver F) (hv : v ∈ Seminorm.openConeOver F)
    (hp : IsQuotientCoveringMap p Γ) (hL : IsHeight p (realClass φ) L) (hh : IsHeight p v h)
    (hq : IsQuotientCoveringMap q Γ) (hi : Continuous i)
    (hiΓ : ∀ (g : Γ) e, i (g • e) = g • i e) (hLi : ∀ e, L (i e) ∈ range ((↑) : ℤ → ℝ))
    (hPc : Continuous P) (hP : ∀ (g : Γ) e, P (g • e) = g • P e)
    (hLP : ∀ e, L (i (P e)) = L (i e) + 1) (hT : IsCircleCompletion j c) (he : Continuous e)
    (hei : Function.Injective e) (ho : IsOpen (range (e ∘ j))) {a b : ℕ} (hS' : IsOfType S' a 0 b)
    (hab : 2 < 2 * a + b)
    (hsc : ∀ x, q x ∈ range (e ∘ j) →
      SimplyConnectedSpace (connectedComponentIn (q ⁻¹' range (e ∘ j)) x))
    {s : ℕ} (hs : 0 < s) {r : T ≃ₜ T} (hr : ∀ x t, q x = e t → q (P^[s] x) = e (r t)) {m : ℕ}
    (hm : 0 < m) (hrm : r ^ m = 1) :
    ∃ c > 0, ∃ C, ∀ x, q x ∈ range e → ∀ n : ℕ, h (i x) + c * n ≤ h (i (P^[n] x)) + C := by
  have hA : IsOfType (range (e ∘ j)) a 0 b :=
    .of_homeomorph hS' (hT.isOpenEmbedding_comp he hei ho).isEmbedding.toHomeomorph
  have hrk : ∀ (k : ℕ) x t, q x = e t → q (P^[s * k] x) = e ((r ^ k) t) := fun k => by
    induction k with
    | zero => exact fun x t h => h
    | succ k ih =>
      intro x t h
      rw [mul_add, mul_one, Function.iterate_add_apply, ih _ _ (hr x t h), pow_succ]
      rfl
  obtain ⟨⟨_, z, rfl⟩⟩ := hA.connectedSpace.toNonempty
  obtain ⟨x, hx⟩ := hq.surjective ((e ∘ j) z)
  have hxA : q x ∈ range (e ∘ j) := ⟨z, hx.symm⟩
  obtain ⟨c', hc', C, hC⟩ := exists_forall_add_le_iterate_of_isOfType hF hφ hv hp hL hh hq hi hiΓ
    hLi hPc hP hLP hA hab (m := s * m) (Nat.mul_pos hs hm) (fun x ⟨z, hz⟩ => by
      rw [hrk m x _ hz.symm, hrm]
      exact hz) hxA (hsc x hxA)
  have hcl : range e ⊆ closure (range (e ∘ j)) :=
    he.range_subset_closure_image_dense hT.denseRange |>.trans (by rw [range_comp])
  have := hh.continuous
  exact ⟨c', hc', C, fun x hx n => forall_le_of_closure hq.isOpenQuotientMap.isOpenMap
    (f := fun x => h (i x) + c' * n) (g := fun x => h (i (P^[n] x)) + C) (by fun_prop)
    ((this.comp (hi.comp (hPc.iterate n))).add continuous_const) (fun x hx => hC n x hx) (hcl hx)⟩

/-- An isotopy does not change functions with integer values. -/
theorem apply_eq_of_isotopicThrough {E : Type*} [TopologicalSpace E] {G : Subgroup (E ≃ₜ E)}
    {P P' : E ≃ₜ E} (h : IsotopicThrough G P P') {l : E → ℝ} (hl : Continuous l)
    (hlE : ∀ e, l e ∈ range ((↑) : ℤ → ℝ)) (x : E) : l (P' x) = l (P x) := by
  obtain ⟨F, h0, h1, -⟩ := Homeomorph.isotopicThrough_iff.1 h
  rw [← h0, ← h1]
  exact (isPreconnected_univ (α := unitInterval)).constant_of_mapsTo (f := fun t => l (F (t, x)))
    (image_univ ▸ IsDiscrete.univ.image Int.isClosedEmbedding_coe_real.isInducing)
    (by fun_prop) (fun t _ => hlE _) (mem_univ 1) (mem_univ 0)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] {g n d : ℕ} {γ : Fin d → ℝ → S}
  {κ : Fin d → unitInterval × Circle → S} {Q : Piece γ → Set S} {j : S → S}

/-- **Growth over the pieces.**  Let `v = ε φ + ∑ cᵢ βᵢ` over a fibred face, `φ ^ m` remaining
positive along the field `X` when one of the `βᵢ` is taken away, and cut the fibre `S` of `φ` along
a system of curves.  Let `P` lift a homeomorphism of `S`, isotopic to the monodromy, to the integer
levels of the universal covering.  If a power of the homeomorphism acts on a piece with finite order
or as a stretched map, then the heights of `v` grow along the orbits of `P` that start over the
piece. -/
theorem exists_forall_add_le_of_isPieceModel (hF : IsFibredFace nrm F)
    {X : (x : N) → TangentSpace (𝓡∂ 3) x}
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {ι : Type*} [Fintype ι]
    {β : ι → FundamentalGroup N x₀ →* Multiplicative ℤ} {m : ℕ} {ε : ℝ} {c : ι → ℝ}
    (hX : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (X x) 0 = 0)
    (hφ : realClass φ ∈ Seminorm.openConeOver F) (hm : 0 < m) (hε : 0 < ε) (hc : ∀ i, 0 ≤ c i)
    (hv : v ∈ Seminorm.openConeOver F) (hvβ : v = ε • realClass φ + ∑ i, c i • realClass (β i))
    (hβ : ∀ i, realClass (β i) ∈ Seminorm.openConeOver F ∧
        realClass (φ ^ m * (β i)⁻¹) ∈ Seminorm.openConeOver F ∧
        IsPositiveAlong X (realClass (φ ^ m * (β i)⁻¹)))
    {f : C(N, Circle)} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
    (hfX : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) f x (X x))
    (hfφ : ∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    (hp : IsQuotientCoveringMap p Γ) {L : C(Y, ℝ)} (hL : ∀ y, Circle.exp (2 * π * L y) = f (p y))
    (hh : IsHeight p v h) (hi : IsClosedEmbedding i) (hiL : range i = L ⁻¹' range ((↑) : ℤ → ℝ))
    (hiΓ : ∀ (g : Γ) e, i (g • e) = g • i e)
    (hE : ∀ x : E, SimplyConnectedSpace (connectedComponent x))
    (oS : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    (hγ : IsPantsSystem (range fun i => range (γ i))) (hcut : IsCut γ κ Q j)
    {q : E → S} (hq : IsQuotientCoveringMap q Γ) {P₀ P : E ≃ₜ E}
    (hLP₀ : ∀ e, L (i (P₀ e)) = L (i e) + 1) (hPP : IsotopicThrough (equivariantHomeo Γ E) P₀ P)
    {f' : S → S} (hPq : ∀ x, q (P x) = f' (q x)) {k : Piece γ} {r : Q k ≃ₜ Q k}
    (hr : IsPieceModel ((hcut.mapsTo k).restrict j k.1 (Q k)) r) {s : ℕ} (hs : 0 < s)
    (hrf : ∀ x : Q k, f'^[s] x = r x) :
    ∃ c > 0, ∃ C, ∀ x, q x ∈ Q k → ∀ n : ℕ, h (i x) + c * n ≤ h (i (P^[n] x)) + C := by
  obtain ⟨hnrm, ⟨o⟩, hFtop, -⟩ := id hF
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have := hS.connectedSpace
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) S
  have : CompactSpace (Q k) := isCompact_iff_compactSpace.1 (hcut.isClosed k).isCompact
  have ho := hcut.isOpen_range oS hS hgn hγ k
  have hsc := fun y hy => hcut.simplyConnectedSpace_connectedComponentIn oS hS hgn hγ hq hE
    (k := k) (y := y) hy
  have hLφ : IsHeight p (realClass φ) L := isHeight_of_exp_eq hfφ hL
  have hP : ∀ (g : Γ) e, P (g • e) = g • P e := hPP.mem_right
  have hLP : ∀ e, L (i (P e)) = L (i e) + 1 := fun e =>
    (apply_eq_of_isotopicThrough hPP (l := fun e => L (i e)) (L.continuous.comp hi.continuous)
      (fun e => hiL.subset (mem_range_self e)) e).trans (hLP₀ e)
  have hrP : ∀ x (t : Q k), q x = t → q (P^[s] x) = r t := fun x t hx => by
    rw [← hrf, ← hx]
    exact Semiconj.iterate_right hPq s x
  obtain ⟨a, b, T, Tbar, _, _, _, ι', hι', hab, ⟨l, hl, hrl⟩ |
    ⟨δ, A, M, ψ, k', c', hδ, hψ, hM, hk', hrk⟩⟩ := hr
  · -- a piece of finite order
    obtain ⟨a', b', hab', hR⟩ := hγ.exists_isOfType oS hS hgn k.2
    obtain ⟨_, cc, hcc, -⟩ := hcut.exists_completion k
    have := exists_forall_add_le_of_pow_eq_one hF hφ hv hp hLφ hh hq hi.continuous hiΓ
      (fun e => hiL.subset (mem_range_self e)) P.continuous hP hLP hcc continuous_subtype_val
      Subtype.val_injective ho hab' hR hsc hs hrP hl hrl
    simpa using this
  · -- a stretched piece
    choose b hb using fun j => exists_isHeight p (realClass (β j))
    have hk : range ((↑) ∘ k' : T → S) =
        range ((↑) ∘ (hcut.mapsTo k).restrict j k.1 (Q k) : k.1 → S) := by
      rw [range_comp, hk', range_comp]
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, q y₀ ∈ range ((↑) ∘ k' : T → S) := by
      obtain ⟨t⟩ := hι'.isOfType.connectedSpace.toNonempty
      obtain ⟨y, hy⟩ := hq.surjective (k' t)
      exact ⟨y, t, hy.symm⟩
    rw [← hk] at ho hsc
    refine ⟨ε, hε, IsHeight.exists_forall_add_le_of_sum hp.isOpenQuotientMap.isQuotientMap hc hvβ
      hh hLφ hb hLP (A := {x | q x ∈ Q k}) fun i' => ?_⟩
    obtain ⟨hne, hadd⟩ := thurstonNormOfHom_mul hnrm hFtop (hβ i').2.1 (hβ i').1
    rw [inv_mul_cancel_right] at hadd
    obtain ⟨C, hC⟩ := exists_forall_iterate_le_of_isBlowUp o hm hf hX htan hfX hfφ (hβ i').2.2
      hne hadd hp hL (hb i') hi hiL hiΓ hq hP hLP hι' hab hδ hψ hM continuous_subtype_val
      Subtype.val_injective ho hs (fun y t hy => (hrP y _ hy).trans (congrArg _ (hrk t))) hy₀
      (hsc y₀ hy₀)
    exact ⟨C, fun e he n => by simpa using hC 0 n e ⟨⟨_, he⟩, rfl⟩⟩

end FurtherTheorems.FibredClass
