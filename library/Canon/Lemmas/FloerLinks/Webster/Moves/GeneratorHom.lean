import Canon.Lemmas.FloerLinks.Webster.Moves.GeneratorIso

/-!
# Maps out of a product of bimodules with two generators

Let the left factor of a product be generated on the left by a homogeneous element and the right
factor on the right by one. An element of another bimodule, of the sum of their degrees, that is
killed by what kills either generator and that is balanced like their tensor, is the value of a
map of bimodules on that tensor.

## Main results

* `FloerLinks.Webster.exists_prodBimoduleHom_of_generators`: the map.
-/

universe u v w

open CategoryTheory MulOpposite
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule

noncomputable section

namespace FloerLinks.Webster

variable {k : Type w} [CommRing k] {A B E : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring E] [Algebra k E] {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ] {ℰ : ℤ → Submodule k E} [GradedAlgebra ℰ]

omit [GradedAlgebra ℬ] in
/-- In a bimodule generated on the left by a homogeneous element, a homogeneous element is a
homogeneous one times that element. -/
theorem exists_homogeneous_smul_of_generator {G : GradedBimodule 𝒜 ℬ ℤ} {g : G.carrier} {d : ℤ}
    (hg : g ∈ G.deg d) (hgen : ∀ x, ∃ a : A, a • g = x) {z : ℤ} {x : G.carrier}
    (hx : x ∈ G.deg z) : ∃ a ∈ 𝒜 (z - d), a • g = x := by
  obtain ⟨a, rfl⟩ := hgen x
  suffices key : ∃ a' ∈ 𝒜 (z - d), a' • g = G.toRight.proj z (a • g) by
    rwa [G.toRight.proj_of_mem hx] at key
  clear hx
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact ⟨0, zero_mem _, by rw [zero_smul, map_zero]⟩
  | @homogeneous n a =>
    have hm : (a : A) • g ∈ G.deg (n + d) := G.smul_mem a.2 hg
    rcases eq_or_ne (n + d) z with h | h
    · subst h
      exact ⟨a, by rw [add_sub_cancel_right]; exact a.2, (G.toRight.proj_of_mem hm).symm⟩
    · refine ⟨0, zero_mem _, ?_⟩
      rw [zero_smul]
      exact (G.toRight.proj_of_mem_ne hm h).symm
  | add a a' ha ha' =>
    obtain ⟨c, hc, hc'⟩ := ha
    obtain ⟨c', hd, hd'⟩ := ha'
    exact ⟨c + c', add_mem hc hd, by rw [add_smul, add_smul, map_add, hc', hd']⟩

/-- **A map out of a product, from the values at the two generators.** -/
theorem exists_prodBimoduleHom_of_generators {G : GradedBimodule 𝒜 ℬ ℤ} {H : GradedBimodule ℬ ℰ ℤ}
    {P : GradedBimodule 𝒜 ℰ ℤ} {g : G.carrier} {d : ℤ} (hg : g ∈ G.deg d)
    (hgen : ∀ x, ∃ a : A, a • g = x) {h : H.carrier} {d' : ℤ} (hh : h ∈ H.deg d')
    (hgen' : ∀ y, ∃ c : E, op c • h = y) {p : P.carrier} (hp : p ∈ P.deg (d + d'))
    (hker : ∀ a : A, a • g = 0 → a • p = 0) (hker' : ∀ c : E, op c • h = 0 → op c • p = 0)
    (hbal : ∀ t : B, ∃ (a : A) (c : E), op t • g = a • g ∧ t • h = op c • h ∧ a • p = op c • p) :
    ∃ f : prodBimodule G H ⟶ P, f.1 (prodTmul G H g h) = p ∧
      ∀ (a : A) (c : E), f.1 (prodTmul G H (a • g) (op c • h)) = a • op c • p := by
  choose α hα using hgen
  choose γ hγ using hgen'
  have hcomm : ∀ (a : A) (c : E) (m : P.carrier), a • op c • m = op c • a • m :=
    fun a c m => smul_comm a (op c) m
  have hα' : ∀ {a : A} {x}, a • g = x → α x • p = a • p := fun {a x} e => sub_eq_zero.1 <| by
    rw [← sub_smul]
    exact hker _ (by rw [sub_smul, hα, e, sub_self])
  have hγ' : ∀ {c : E} {y}, op c • h = y → op (γ y) • p = op c • p := fun {c y} e =>
    sub_eq_zero.1 <| by
      rw [← sub_smul, ← MulOpposite.op_sub]
      exact hker' _ (by rw [MulOpposite.op_sub, sub_smul, hγ, e, sub_self])
  have hval : ∀ (a : A) (c : E), α (a • g) • op (γ (op c • h)) • p = a • op c • p := fun a c => by
    rw [hγ' rfl, hcomm, hα' rfl, hcomm]
  let φ : G.carrier →+ H.carrier →+ P.carrier :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => α x • op (γ y) • p) fun y y' => by
      rw [hγ' (show op (γ y + γ y') • h = y + y' by rw [MulOpposite.op_add, add_smul, hγ, hγ]),
        MulOpposite.op_add, add_smul, smul_add]) fun x x' => AddMonoidHom.ext fun y => by
      show α (x + x') • op (γ y) • p = α x • op (γ y) • p + α x' • op (γ y) • p
      rw [hcomm, hα' (show (α x + α x') • g = x + x' by rw [add_smul, hα, hα]), ← hcomm, add_smul]
  let F : (prodBimodule G H).carrier →+ P.carrier :=
    BalancedTensorProduct.lift φ fun x t y => by
      obtain ⟨a, c, ha, hc, hac⟩ := hbal t
      show α (op t • x) • op (γ y) • p = α x • op (γ (t • y)) • p
      conv_lhs => rw [← hα x, ← hγ y, ← smul_comm (α x) (op t) g, ha, ← mul_smul, hval]
      conv_rhs =>
        rw [← hα x, ← hγ y, smul_comm t (op (γ y)) h, hc, ← mul_smul, ← MulOpposite.op_mul, hval,
          MulOpposite.op_mul, mul_smul, ← hac, ← hcomm, ← mul_smul]
  have hF : ∀ a c, F (prodTmul G H (a • g) (op c • h)) = a • op c • p := hval
  refine ⟨⟨F, fun a z => ?_, fun b z => ?_, fun z x hx => ?_⟩, ?_, hF⟩
  · induction z using tmulHom_induction with
    | zero =>
      exact (congrArg F (smul_zero (A := (prodBimodule G H).carrier) a)).trans
        ((map_zero F).trans ((congrArg (a • ·) (map_zero F)).trans (smul_zero a)).symm)
    | add z z' hz hz' =>
      exact ((congrArg F (smul_add (A := (prodBimodule G H).carrier) a z z')).trans
        (map_add F _ _)).trans
        ((congrArg₂ (· + ·) hz hz').trans
          ((congrArg (a • ·) (map_add F z z')).trans (smul_add a _ _)).symm)
    | tmul x y =>
      rw [← hα x, ← hγ y]
      show F (prodTmul G H (a • α x • g) (op (γ y) • h)) =
        a • F (prodTmul G H (α x • g) (op (γ y) • h))
      rw [← mul_smul, hF, hF, mul_smul]
  · induction z using tmulHom_induction with
    | zero =>
      exact (congrArg F (smul_zero (A := (prodBimodule G H).carrier) b)).trans
        ((map_zero F).trans ((congrArg (b • ·) (map_zero F)).trans (smul_zero b)).symm)
    | add z z' hz hz' =>
      exact ((congrArg F (smul_add (A := (prodBimodule G H).carrier) b z z')).trans
        (map_add F _ _)).trans
        ((congrArg₂ (· + ·) hz hz').trans
          ((congrArg (b • ·) (map_add F z z')).trans (smul_add b _ _)).symm)
    | tmul x y =>
      rw [← hα x, ← hγ y]
      show F (prodTmul G H (α x • g) (b • op (γ y) • h)) =
        b • F (prodTmul G H (α x • g) (op (γ y) • h))
      rw [← MulOpposite.op_unop b, ← mul_smul, ← MulOpposite.op_mul, hF, hF, MulOpposite.op_mul,
        mul_smul, hcomm, ← hcomm (α x) b.unop]
  · induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, i', m, hm, q, hq, rfl, rfl⟩ := hx
      obtain ⟨a, ha, rfl⟩ := exists_homogeneous_smul_of_generator hg (fun x => ⟨_, hα x⟩) hm
      obtain ⟨c, hc, rfl⟩ := exists_homogeneous_of_generator hh (fun y => ⟨_, hγ y⟩) hq
      show F (prodTmul G H (a • g) (op c • h)) ∈ _
      rw [hF]
      have h1 := P.smul_mem ha (P.op_smul_mem hc hp)
      simp only [Int.cast_id] at h1
      convert h1 using 2
      ring
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => exact (congrArg (· ∈ _) (map_neg F x)).mpr (neg_mem hx)
  · have := hF 1 1
    rwa [one_smul, MulOpposite.op_one, one_smul, one_smul, one_smul] at this

end FloerLinks.Webster

end
