/-
The Turaev moves on systems of arcs with two-tensors at the crossings.
-/
import Canon.Lemmas.Hopf.FramedMoves.LocalArcs
import Canon.Lemmas.Hopf.RMatrix

/-!
# The Turaev moves with two-tensors at the crossings

The values read from the two sides of a move agree when the two-tensors at the crossings satisfy an
identity in a tensor power of the Hopf algebra: `R₂₁⁻¹` and `R` cancel for the second Reidemeister
move, the Yang–Baxter equation is used for the third one, and the antipode for a crossing next to a
maximum.  A curl on a strand gives one element of the Hopf algebra on this strand.
-/

open HopfAlgebra Hopf TensorProduct

namespace Supplements.FramedMoves

open Arcs

variable {k A M : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] [AddCommGroup M] [Module k M]
  {g : A} {N : ℕ} {s : Arcs A} {φ : Arcs A → M}

/-- The second Reidemeister move: two crossings of the same strands, with opposite two-tensors. -/
theorem tensorSum_second (hg : IsPivotalElem k g) (hφ : IsLinear k g N φ) (hs : Valid k g N s)
    {b : ℕ} (hb : b + 1 < N) {z z' : A ⊗[k] A} (h : TensorProduct.comm k A A z' * z = 1) :
    (tensorSum z fun x y => tensorSum z' fun x' y' =>
      φ ((((s.attach k (two b x y)).cross b).attach k (two b x' y')).cross b)) = φ s := by
  obtain ⟨L, hL⟩ := hφ.two hg hs hb
  have h1 : ∀ x y : A, (tensorSum z' fun x' y' =>
      φ ((((s.attach k (two b x y)).cross b).attach k (two b x' y')).cross b)) =
        L (TensorProduct.comm k A A z' * x ⊗ₜ y) := by
    intro x y
    refine tensorSum_eq (L ∘ₗ LinearMap.mulRight k (x ⊗ₜ y) ∘ₗ
      (TensorProduct.comm k A A).toLinearMap) (fun x' y' => ?_) z'
    rw [pass_pass_self, ← hL]
    exact congrArg L (Algebra.TensorProduct.tmul_mul_tmul y' x x' y)
  simp only [h1]
  refine (tensorSum_eq (L ∘ₗ LinearMap.mulLeft k (TensorProduct.comm k A A z'))
    (fun x y => rfl) z).trans ?_
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, h, Algebra.TensorProduct.one_def, hL]
  have h2 : two b (1 : A) 1 = 1 := by
    funext a
    simp [two]
  rw [h2, attach_one]

/-- A strand passes through the left or through the right end of a maximum: the two-tensors at the
crossings differ by a flip and an antipode. -/
theorem tensorSum_turn (hg : IsPivotalElem k g) (hφ : IsLinear k g (N + 2) φ) (hs : Valid k g N s)
    {l : ℕ} (hl : l < N) {z z' : A ⊗[k] A}
    (h : (antipode k).lTensor A (TensorProduct.comm k A A z') = z) :
    (tensorSum z fun x y => φ (((s.cap k g (l + 1)).attach k (two l x y)).cross l)) =
      tensorSum z' fun x y => φ (((s.cap k g l).attach k (two (l + 1) x y)).cross (l + 1)) := by
  obtain ⟨L, hL⟩ := (hφ.cross (b := l) (by omega)).two hg (hs.cap hg (b := l + 1) (by omega))
    (b := l) (by omega)
  rw [tensorSum_eq L hL, ← h]
  symm
  refine tensorSum_eq (L ∘ₗ (antipode k).lTensor A ∘ₗ (TensorProduct.comm k A A).toLinearMap)
    (fun x y => ?_) z'
  rw [← cap_turn hg, ← hL]
  rfl

/-- The element `∑ β g α` that a curl with the two-tensor `∑ α ⊗ β` puts on its strand. -/
noncomputable def curlElement (g : A) : A ⊗[k] A →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ (LinearMap.mulLeft k g).rTensor A

/-- A curl on the right of a strand. -/
theorem tensorSum_curl (hg : IsPivotalElem k g) (hφ : IsLinear k g N φ) (hs : Valid k g N s)
    {l : ℕ} (hl : l < N) (z : A ⊗[k] A) :
    (tensorSum z fun x y =>
      if (((s.cap k g (l + 1)).attach k (two l x y)).cross l).mate (l + 1) = l + 1 + 1 then 0
      else φ ((((s.cap k g (l + 1)).attach k (two l x y)).cross l).cup g (l + 1))) =
      φ (s.attach k (Function.update 1 l (curlElement g z))) := by
  obtain ⟨L, hL⟩ := hφ.attach hg hs 1 hl
  rw [hL]
  refine tensorSum_eq (L ∘ₗ curlElement g) (fun x y => ?_) z
  rw [if_neg, curl hs, hL]
  · exact congrArg L (mul_assoc y g x).symm
  · change exch l ((s.cap k g (l + 1)).mate (exch l (l + 1))) ≠ _
    have h1 : exch l (l + 1) = l := by unfold exch; split_ifs <;> omega
    have h2 : ∀ c, exch l (ins (l + 1) c) ≠ l + 1 + 1 := by
      intro c; unfold exch ins; split_ifs <;> omega
    rw [h1]
    simp only [cap]
    rw [if_neg (by omega), if_neg (by omega)]
    exact h2 _

/-- Each of three elements at neighbouring places may be put last. -/
theorem three_eq_update (l : ℕ) (x y z : A) :
    three l x y z = Function.update (three l 1 y z) l x ∧
      three l x y z = Function.update (three l x 1 z) (l + 1) y ∧
      three l x y z = Function.update (three l x y 1) (l + 2) z := by
  refine ⟨?_, ?_, ?_⟩ <;> funext a
  · by_cases h : a = l <;> simp [three, h]
  · by_cases h : a = l + 1 <;> simp [three, h]
  · by_cases h : a = l + 2 <;> simp [three, h]

/-- A linear function is trilinear in the elements put on three neighbouring strands. -/
theorem IsLinear.three (hg : IsPivotalElem k g) (hφ : IsLinear k g N φ) (hs : Valid k g N s)
    {l : ℕ} (hl : l + 2 < N) : ∃ L : (A ⊗[k] A) ⊗[k] A →ₗ[k] M, ∀ x y z,
      L ((x ⊗ₜ y) ⊗ₜ z) = φ (s.attach k (Arcs.three l x y z)) := by
  have h1 : ∀ z, ∃ L : A ⊗[k] A →ₗ[k] M, ∀ x y,
      L (x ⊗ₜ y) = φ (s.attach k (Arcs.three l x y z)) := by
    intro z
    refine exists_lift (fun y => ?_) fun x => ?_
    · obtain ⟨L, hL⟩ := hφ.attach hg hs (Arcs.three l 1 y z) (p := l) (by omega)
      exact ⟨L, fun x => by rw [(three_eq_update l x y z).1, hL]⟩
    · obtain ⟨L, hL⟩ := hφ.attach hg hs (Arcs.three l x 1 z) (p := l + 1) (by omega)
      exact ⟨L, fun y => by rw [(three_eq_update l x y z).2.1, hL]⟩
  choose L hL using h1
  have h2 : ∀ t, ∃ L' : A →ₗ[k] M, ∀ z, L z t = L' z := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, fun z => map_zero _⟩
    | tmul x y =>
      obtain ⟨L', hL'⟩ := hφ.attach hg hs (Arcs.three l x y 1) hl
      exact ⟨L', fun z => by rw [hL, (three_eq_update l x y z).2.2, hL']⟩
    | add t t' h h' =>
      obtain ⟨L₁, h₁⟩ := h
      obtain ⟨L₂, h₂⟩ := h'
      exact ⟨L₁ + L₂, fun z => by rw [map_add, h₁, h₂, LinearMap.add_apply]⟩
  choose L' hL' using h2
  exact ⟨TensorProduct.lift (LinearMap.mk₂ k (fun t z => L z t) (fun t t' z => map_add _ _ _)
    (fun c t z => map_smul _ _ _) (fun t z z' => by simp only [hL', map_add])
    fun c t z => by simp only [hL', map_smul]), fun x y z => hL z x y⟩

/-- The third Reidemeister move: three crossings of three strands, with a solution of the
Yang–Baxter equation at each of them. -/
theorem tensorSum_third (hg : IsPivotalElem k g) (hφ : IsLinear k g N φ) (hs : Valid k g N s)
    {l : ℕ} (hl : l + 2 < N) {z : A ⊗[k] A}
    (h : leg12 k z * leg13 k z * leg23 k z = leg23 k z * leg13 k z * leg12 k z) :
    (tensorSum z fun x₁ y₁ => tensorSum z fun x₂ y₂ => tensorSum z fun x₃ y₃ =>
      φ ((((((s.attach k (two l x₁ y₁)).cross l).attach k (two (l + 1) x₂ y₂)).cross
        (l + 1)).attach k (two l x₃ y₃)).cross l)) =
      tensorSum z fun x₁ y₁ => tensorSum z fun x₂ y₂ => tensorSum z fun x₃ y₃ =>
        φ ((((((s.attach k (two (l + 1) x₁ y₁)).cross (l + 1)).attach k (two l x₂ y₂)).cross
          l).attach k (two (l + 1) x₃ y₃)).cross (l + 1)) := by
  obtain ⟨L, hL⟩ := (((hφ.cross (b := l) (by omega)).cross (b := l + 1) (by omega)).cross
    (b := l) (by omega)).three hg hs hl
  simp only [pass_left, pass_right, ← hL]
  have h1 : ∀ x₁ y₁ x₂ y₂ : A, (tensorSum z fun x₃ y₃ =>
      L (((x₂ * x₁) ⊗ₜ[k] (x₃ * y₁)) ⊗ₜ[k] (y₃ * y₂))) =
        L (leg23 k z * (((x₂ * x₁) ⊗ₜ y₁) ⊗ₜ y₂)) := fun x₁ y₁ x₂ y₂ =>
    tensorSum_eq (L ∘ₗ LinearMap.mulRight k (((x₂ * x₁) ⊗ₜ y₁) ⊗ₜ y₂) ∘ₗ (leg23 k).toLinearMap)
      (fun x₃ y₃ => by simp) z
  have h2 : ∀ x₁ y₁ : A, (tensorSum z fun x₂ y₂ =>
      L (leg23 k z * (((x₂ * x₁) ⊗ₜ y₁) ⊗ₜ y₂))) =
        L (leg23 k z * (leg13 k z * ((x₁ ⊗ₜ y₁) ⊗ₜ 1))) := fun x₁ y₁ =>
    tensorSum_eq (L ∘ₗ LinearMap.mulLeft k (leg23 k z) ∘ₗ LinearMap.mulRight k ((x₁ ⊗ₜ y₁) ⊗ₜ 1) ∘ₗ
      (leg13 k).toLinearMap) (fun x₃ y₃ => by simp) z
  have h3 : ∀ x₁ y₁ x₂ y₂ : A, (tensorSum z fun x₃ y₃ =>
      L (((x₃ * x₂) ⊗ₜ[k] (y₃ * x₁)) ⊗ₜ[k] (y₂ * y₁))) =
        L (leg12 k z * ((x₂ ⊗ₜ x₁) ⊗ₜ (y₂ * y₁))) := fun x₁ y₁ x₂ y₂ =>
    tensorSum_eq (L ∘ₗ LinearMap.mulRight k ((x₂ ⊗ₜ x₁) ⊗ₜ (y₂ * y₁)) ∘ₗ (leg12 k).toLinearMap)
      (fun x₃ y₃ => by simp) z
  have h4 : ∀ x₁ y₁ : A, (tensorSum z fun x₂ y₂ =>
      L (leg12 k z * ((x₂ ⊗ₜ x₁) ⊗ₜ (y₂ * y₁)))) =
        L (leg12 k z * (leg13 k z * ((1 ⊗ₜ x₁) ⊗ₜ y₁))) := fun x₁ y₁ =>
    tensorSum_eq (L ∘ₗ LinearMap.mulLeft k (leg12 k z) ∘ₗ LinearMap.mulRight k ((1 ⊗ₜ x₁) ⊗ₜ y₁) ∘ₗ
      (leg13 k).toLinearMap) (fun x₃ y₃ => by simp) z
  simp only [h1, h2, h3, h4]
  rw [mul_assoc, mul_assoc] at h
  exact (tensorSum_eq (L ∘ₗ LinearMap.mulLeft k (leg23 k z) ∘ₗ LinearMap.mulLeft k (leg13 k z) ∘ₗ
    (leg12 k).toLinearMap) (fun _ _ => rfl) z).trans ((congrArg L h).symm.trans
    (tensorSum_eq (L ∘ₗ LinearMap.mulLeft k (leg12 k z) ∘ₗ LinearMap.mulLeft k (leg13 k z) ∘ₗ
      (leg23 k).toLinearMap) (fun _ _ => rfl) z).symm)

end Supplements.FramedMoves
