/-
Vertex defects in the theories of the group of order two.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.SignSteps

/-!
# Vertex defects in the theories of the group of order two

In the toric code and in the semion model the product of the three labels at a vertex is `1` if the
vertex is admissible, and the label of the string if a string ends there.

## Main results

* `FurtherNotions.BoundaryStrings.isAdmissibleAt_signConfig_iff`: the admissible vertices.
* `FurtherNotions.BoundaryStrings.exists_config_signConfig_iff`: the ends of a string.
-/

open CombinatorialMapB FusionTheory LatticeConjectures SignModel

namespace FurtherNotions.BoundaryStrings

section

variable {D V E F : Type*} [Fintype D] {Γ : CombinatorialMapB D V E F} (hΓ : Γ.IsTrivalent)
include hΓ

/-- A product over the darts at a vertex of a trivalent map has three factors. -/
theorem prod_vert_eq [DecidableEq V] {A : Type*} [CommMonoid A] (f : D → A) (r : D) :
    ∏ d with Γ.vert d = Γ.vert r, f d = f r * (f (Γ.rot r) * f (Γ.rot (Γ.rot r))) := by
  classical
  have hs : ({d | Γ.vert d = Γ.vert r} : Finset D) = {r, Γ.rot r, Γ.rot (Γ.rot r)} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun h => hΓ.eq_or_eq_or_eq_of_vert_eq h, ?_⟩
    rintro (rfl | rfl | rfl) <;> simp only [Γ.vert_rot_apply]
  rw [hs, Finset.prod_insert (by simp [(hΓ.rot_ne r).symm, (hΓ.rot_rot_ne r).symm]),
    Finset.prod_pair (hΓ.rot_rot_ne_rot r).symm]

/-- At each vertex of a trivalent map there is an edge that is no loop. -/
theorem exists_vert_flip_ne (v : V) : ∃ d, Γ.vert d = v ∧ Γ.vert (Γ.flip d) ≠ v := by
  classical
  obtain ⟨r, rfl⟩ := Γ.vert_surjective v
  by_contra! h
  have h₁ : ∏ d with Γ.vert d = Γ.vert r, (-1 : ℤˣ) = 1 :=
    Finset.prod_involution (fun d _ => Γ.flip d) (fun _ _ => by decide) (fun d _ _ => Γ.flip_ne d)
      (fun d hd => by simpa using h d (by simpa using hd)) fun d _ => Γ.flip_flip d
  exact absurd ((prod_vert_eq hΓ _ r).symm.trans h₁) (by decide)

end

variable {D : Type} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} (w : Bool) (hΓ : Γ.IsTrivalent)
  (b : {dir : E → D // Γ.IsBranching dir}) (l : E → ℤˣ) (v : V)
include hΓ

omit [DecidableEq E] in
/-- A configuration is admissible at a vertex if the product of the three labels there is `1`. -/
theorem isAdmissibleAt_signConfig_iff :
    (signTheory w).IsAdmissibleAt Γ b.1 (signConfig w l) v ↔
      ∏ d with Γ.vert d = v, l (Γ.edge d) = 1 := by
  obtain ⟨r, ⟨rfl, hr⟩, hr'⟩ := b.2.existsUnique_isRoot hΓ v
  have hadm : (signTheory w).IsAdmissibleAt Γ b.1 (signConfig w l) (Γ.vert r) ↔
      ∃ x, (signTheory w).IsStateAt Γ b.1 (signConfig w l) r x := by
    refine ⟨fun h => h r rfl (Or.inl hr), ?_⟩
    rintro h r' hv (h' | h')
    · rwa [hr' r' ⟨hv, h'⟩]
    · exact absurd hr (h' r rfl)
  have hsign : ∀ p q t : ℤˣ, (q * t = p ↔ p * (q * t) = 1) ∧ (t * q = p ↔ p * (q * t) = 1) := by
    decide
  simp only [hadm, isStateAt_signConfig b w l hr, exists_eq_left, prod_vert_eq hΓ, firstLeg,
    secondLeg]
  split_ifs
  exacts [(hsign _ _ _).1, (hsign _ _ _).2]

/-- A configuration comes from one that is admissible at a vertex by fusing a string `s` into one of
the edges there that are no loops if and only if the product of the three labels is `s`. -/
theorem exists_config_signConfig_iff (s : ℤˣ) :
    (∃ d c₀, Γ.vert d = v ∧ Γ.vert (Γ.flip d) ≠ v ∧ (signTheory w).IsAdmissibleAt Γ b.1 c₀ v ∧
      (∀ x, x ≠ Sum.inl (Γ.edge d) → signConfig w l x = c₀ x) ∧ Nonempty ((signTheory w).V s
        ((signTheory w).dartLabel Γ c₀ d) ((signTheory w).dartLabel Γ (signConfig w l) d))) ↔
    ∏ d with Γ.vert d = v, l (Γ.edge d) = s := by
  have key {l₀ : E → ℤˣ} {d : D} (hd : Γ.vert d = v) (hd' : Γ.vert (Γ.flip d) ≠ v)
      (h : ∀ e, e ≠ Γ.edge d → l e = l₀ e) (hs : s * l₀ (Γ.edge d) = l (Γ.edge d)) :
      ∏ d with Γ.vert d = v, l (Γ.edge d) = s * ∏ d with Γ.vert d = v, l₀ (Γ.edge d) := by
    have hmem : d ∈ ({d | Γ.vert d = v} : Finset D) := by simpa using hd
    rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem, ← hs, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun d' h' => h _ fun he => ?_
    obtain ⟨hne, h'⟩ := Finset.mem_erase.1 h'
    rcases (Γ.edge_eq_iff _ _).1 he.symm with rfl | rfl
    exacts [hne rfl, hd' (by simpa using h')]
  constructor
  · rintro ⟨d, c₀, hd, hd', h₀, h, hs⟩
    obtain ⟨l₀, rfl⟩ := exists_eq_signConfig w c₀
    obtain ⟨hs⟩ := hs
    rw [key hd hd' (fun e he => ?_) hs.down, (isAdmissibleAt_signConfig_iff w hΓ b l₀ v).1 h₀,
      mul_one]
    obtain ⟨d', rfl⟩ := Γ.edge_surjective e
    exact congrFun (congrArg Subtype.val (h (Sum.inl _) fun h => he (Sum.inl.inj h))) ⟨d', rfl⟩
  · intro h
    obtain ⟨d, hd, hd'⟩ := exists_vert_flip_ne hΓ v
    let l₀ := Function.update l (Γ.edge d) (s * l (Γ.edge d))
    have hs : s * l₀ (Γ.edge d) = l (Γ.edge d) := by
      simp only [l₀, Function.update_self, ← mul_assoc, Int.units_mul_self, one_mul]
    refine ⟨d, signConfig w l₀, hd, hd', ?_, fun x hx => ?_, ⟨⟨hs⟩⟩⟩
    · rw [isAdmissibleAt_signConfig_iff w hΓ]
      exact mul_eq_left.1 ((key hd hd' (fun e he => (Function.update_of_ne he _ _).symm) hs).symm.trans
        h)
    · rcases x with e | v
      · have he : l₀ e = l e := Function.update_of_ne (fun he => hx (congrArg _ he)) _ _
        exact Subtype.ext (funext fun _ => he.symm)
      · rfl

end FurtherNotions.BoundaryStrings
