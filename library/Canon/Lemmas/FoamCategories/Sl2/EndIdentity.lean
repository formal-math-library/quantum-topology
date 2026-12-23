/-
The endomorphisms of a trivial ladder are decorations.
-/
import Canon.Lemmas.FoamCategories.Sl2.BubbleValues
import Canon.Lemmas.FoamCategories.EndIdBubbles
import Canon.Lemmas.FoamCategories.PresentedFunctor.CellTranslate

/-!
# Endomorphisms of trivial ladders

Let the generators of the 2-category `U` of Khovanov and Lauda, with the steps as letters, be
translated into foams so that the relations of `U` go to relations of foams and the dots,
crossings, units and counits go, up to signs, to the dots, moves, creations and annihilations of
rungs.  Then upward foams are translations of diagrams of `U`; closed diagrams of `U` being
polynomials in bubbles, every endomorphism of a trivial ladder is a combination of products of
dots and parameters.

## Main results

* `FoamCat.Sl2.exists_cellTranslate_of_upward`: upward foams are translations.
* `FoamCat.Sl2.bottom_of_translation`: endomorphisms of trivial ladders are decorations.
-/

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} [FoamRelations m] {X : Type} [AddCommGroup X] {α : Fin (m - 1) → X}
  {h : Fin (m - 1) → X →+ ℤ} {Q : Fin (m - 1) → Fin (m - 1) → MvPolynomial (Fin 2) ℤ}
  {c : X → Fin (m - 1) → ℤˣ}
  (θ : KacMoody.Gen (Fin (m - 1)) X (LeftGen (Fin (m - 1)) X) → Option (Labels m) → Cell m)
  {C : X → Option (Labels m) → Prop}
  (hC : ∀ (l : Step m) lam y, C lam y → C (KacMoody.act α l lam) ((Rung.single l).act y))
  (hθ : ∀ g y, C (KacMoody.Gen.reg leftReg g) y → θ g y ∈ foamCells y
    ((KacMoody.Gen.dom leftDom g).map Rung.single) ((KacMoody.Gen.cod leftCod g).map Rung.single))
  (hR : ∀ lam y u v ρ, C lam y → ρ ∈ coreRel ℤ α Q lam u v ∪ extendedRel ℤ α h c lam u v →
    ρ ∈ cells ℤ (KacMoody.act α) (KacMoody.Gen.reg leftReg) (KacMoody.Gen.dom leftDom)
      (KacMoody.Gen.cod leftCod) lam u v →
    cellTranslate Rung.act Rung.single θ y ρ ∈ foamIdeal y (u.map Rung.single) (v.map Rung.single))
  (hdot : ∀ i lam y, C lam y → ∃ r : ℤˣ,
    θ (KacMoody.Gen.dot i lam) y - (r : ℤ) • foamCell y [] (.rungDot (1, i)) [] ∈
      foamIdeal y [.single (1, i)] [.single (1, i)])
  (hcross : ∀ i j lam y, C lam y → ∃ r : ℤˣ,
    θ (KacMoody.Gen.cross i j lam) y - (r : ℤ) • Sl2.pass y [] (1, i) (1, j) [] ∈
      foamIdeal y [.single (1, i), .single (1, j)] [.single (1, j), .single (1, i)])
  (hunit : ∀ i lam y, C lam y → ∃ r : ℤˣ,
    θ (KacMoody.Gen.unit i lam) y - (r : ℤ) • foamCell y [] (.create (-1, i)) [] ∈
      foamIdeal y [] [.single (-1, i), .single (1, i)])
  (hcounit : ∀ i lam y, C lam y → ∃ r : ℤˣ,
    θ (KacMoody.Gen.counit i lam) y - (r : ℤ) • foamCell y [] (.annihilate (1, i)) [] ∈
      foamIdeal y [.single (1, i), .single (-1, i)] [])
  (hlunit : ∀ i lam y, C lam y → ∃ r : ℤˣ,
    θ (Gen.lunit i lam) y - (r : ℤ) • foamCell y [] (.create (1, i)) [] ∈
      foamIdeal y [] [.single (1, i), .single (-1, i)])
  (hlcounit : ∀ i lam y, C lam y → ∃ r : ℤˣ,
    θ (Gen.lcounit i lam) y - (r : ℤ) • foamCell y [] (.annihilate (-1, i)) [] ∈
      foamIdeal y [.single (-1, i), .single (1, i)] [])

omit [FoamRelations m] in
/-- The word of rungs of a word of letters is thin. -/
theorem map_single_injective : Function.Injective (singles : List (Step m) → List (Rung m)) :=
  List.map_injective_iff.2 fun _ _ e => by simpa using e

include hC

/-- The translation of a placed generator whose value is known up to sign. -/
theorem exists_cellTranslate_gen {x : Option (Labels m)} {lam : X} (hx : C lam x)
    (u : List (Step m)) (G : X → KacMoody.Gen (Fin (m - 1)) X (LeftGen (Fin (m - 1)) X))
    (v : List (Step m)) {s t : List (Rung m)} {e : Option (Labels m) → Cell m}
    (hval : ∀ mu y, C mu y → ∃ r : ℤˣ, θ (G mu) y - (r : ℤ) • e y ∈ foamIdeal y s t) :
    ∃ r : ℤˣ, cellTranslate Rung.act Rung.single θ x (KacMoody.gen ℤ α lam u G v) -
        (r : ℤ) • PresentedBicategory.whisk ℤ (singles u) (singles v)
          (e (wordAct Rung.act (singles v) x)) ∈
      foamIdeal x (singles u ++ s ++ singles v) (singles u ++ t ++ singles v) := by
  obtain ⟨r, hr⟩ := hval _ _ (compatible_wordAct hC hx v)
  refine ⟨r, ?_⟩
  rw [KacMoody.gen, cellTranslate_ι, ← map_zsmul, ← map_sub]
  exact whisk_mem_ideal _ _ hr

include hθ hdot hcross hunit hcounit hlunit hlcounit

/-- **Upward foams are translations** of diagrams of `U`. -/
theorem exists_cellTranslate_of_upward {x : Option (Labels m)} {lam : X} (hx : C lam x)
    {u v : List (Rung m)} {f : Cell m} (hf : Upward x u v f) :
    f ∈ foamIdeal x u v ∨ ∀ p, u = singles p → ∃ q, v = singles q ∧
      ∃ ρ ∈ cells ℤ (KacMoody.act α) (KacMoody.Gen.reg leftReg) (KacMoody.Gen.dom leftDom)
        (KacMoody.Gen.cod leftCod) lam p q,
        f - cellTranslate Rung.act Rung.single θ x ρ ∈ foamIdeal x u v := by
  induction hf with
  | ideal h => exact Or.inl h
  | one u =>
    refine Or.inr fun p hp => ⟨p, hp, 1, one_mem_cells _ _, ?_⟩
    simp
  | @add u v f g _ _ ih ih' =>
    rcases ih with h | ih
    · rcases ih' with h' | ih'
      · exact Or.inl (add_mem h h')
      refine Or.inr fun p hp => ?_
      obtain ⟨q, hq, ρ, hρ, hρ'⟩ := ih' p hp
      refine ⟨q, hq, ρ, hρ, ?_⟩
      rw [add_sub_assoc]
      exact add_mem h hρ'
    refine Or.inr fun p hp => ?_
    obtain ⟨q, hq, ρ, hρ, hρ'⟩ := ih p hp
    rcases ih' with h' | ih'
    · refine ⟨q, hq, ρ, hρ, ?_⟩
      rw [add_sub_right_comm]
      exact add_mem hρ' h'
    obtain ⟨q', hq', σ, hσ, hσ'⟩ := ih' p hp
    obtain rfl := map_single_injective (hq'.symm.trans hq)
    refine ⟨q', hq, ρ + σ, add_mem hρ hσ, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact add_mem hρ' hσ'
  | smul r _ ih =>
    refine ih.imp (Submodule.smul_mem _ r) fun ih p hp => ?_
    obtain ⟨q, hq, ρ, hρ, hρ'⟩ := ih p hp
    refine ⟨q, hq, r • ρ, Submodule.smul_mem _ r hρ, ?_⟩
    rw [map_zsmul, ← smul_sub]
    exact Submodule.smul_mem _ r hρ'
  | @mul u v w f g hf hg ih ih' =>
    rcases ih with h | ih
    · exact Or.inl (mul_mem_ideal_of_mem_cells h (Upward.mem_cells hg))
    rcases ih' with h' | ih'
    · exact Or.inl (mul_mem_ideal_of_mem_cells' (Upward.mem_cells hf) h')
    refine Or.inr fun p hp => ?_
    obtain ⟨q, hq, ρ, hρ, hρ'⟩ := ih p hp
    obtain ⟨r, hr, σ, hσ, hσ'⟩ := ih' q hq
    refine ⟨r, hr, ρ * σ, mul_mem_cells hρ hσ, ?_⟩
    have key : ∀ a b A B : Cell m, a * b - A * B = (a - A) * b + A * (b - B) := fun a b A B => by
      noncomm_ring
    have hA : cellTranslate Rung.act Rung.single θ x ρ ∈ foamCells x u v := by
      have := cellTranslate_mem_cells hC hθ hx hρ
      rw [hp, hq]
      exact this
    rw [map_mul, key]
    exact add_mem (mul_mem_ideal_of_mem_cells hρ' (Upward.mem_cells hg))
      (mul_mem_ideal_of_mem_cells' hA hσ')
  | @atom u v f hf =>
    refine Or.inr fun p hp => ?_
    -- one generator, known up to sign
    have finish : ∀ (u' q' : List (Step m))
        (G : X → KacMoody.Gen (Fin (m - 1)) X (LeftGen (Fin (m - 1)) X))
        (v' : List (Step m)) {s t : List (Rung m)} {e : Option (Labels m) → Cell m},
        (∀ mu y, C mu y → ∃ r : ℤˣ, θ (G mu) y - (r : ℤ) • e y ∈ foamIdeal y s t) →
        KacMoody.gen ℤ α lam u' G v' ∈ cells ℤ (KacMoody.act α) (KacMoody.Gen.reg leftReg)
          (KacMoody.Gen.dom leftDom) (KacMoody.Gen.cod leftCod) lam p q' →
        singles u' ++ s ++ singles v' = u → singles u' ++ t ++ singles v' = v →
        v = singles q' →
        PresentedBicategory.whisk ℤ (singles u') (singles v')
          (e (wordAct Rung.act (singles v') x)) = f →
        ∃ q, v = singles q ∧ ∃ ρ ∈ cells ℤ (KacMoody.act α) (KacMoody.Gen.reg leftReg)
          (KacMoody.Gen.dom leftDom) (KacMoody.Gen.cod leftCod) lam p q,
          f - cellTranslate Rung.act Rung.single θ x ρ ∈ foamIdeal x u v := by
      intro u' q' G v' s t e hval hmem hu hv hq he
      obtain ⟨r, hr⟩ := exists_cellTranslate_gen θ hC hx u' G v' hval
      refine ⟨q', hq, (r : ℤ) • KacMoody.gen ℤ α lam u' G v', Submodule.smul_mem _ _ hmem, ?_⟩
      rw [he, hu, hv] at hr
      have h' := Submodule.smul_mem _ (-(r : ℤ)) hr
      rw [smul_sub, smul_smul, neg_mul, Int.units_coe_mul_self, neg_smul, neg_smul, one_smul,
        sub_neg_eq_add, neg_add_eq_sub] at h'
      rwa [map_zsmul]
    cases hf with
    | create p' a q' =>
      obtain rfl : p = p' ++ q' :=
        map_single_injective (hp.symm.trans (List.map_append ..).symm)
      obtain ⟨s, i⟩ := a
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact finish p' (p' ++ [(1, i), (-1, i)] ++ q') (Gen.lunit i) q' (hlunit i)
          (gen_lunit_mem_cells lam p' i q') (by simp) (by simp [singles, Step.reverse])
          (by simp [singles, Step.reverse]) (by rw [whisk_foamCell]; simp)
      · exact finish p' (p' ++ [(-1, i), (1, i)] ++ q') (KacMoody.Gen.unit i) q' (hunit i)
          (gen_unit_mem_cells lam p' i q') (by simp) (by simp [singles, Step.reverse])
          (by simp [singles, Step.reverse]) (by rw [whisk_foamCell]; simp)
    | annihilate p' a q' =>
      obtain rfl : p = p' ++ [a, a.reverse] ++ q' :=
        map_single_injective (hp.symm.trans (by simp [singles]))
      obtain ⟨s, i⟩ := a
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact finish p' (p' ++ q') (KacMoody.Gen.counit i) q' (hcounit i)
          (gen_counit_mem_cells lam p' i q') (by simp [singles, Step.reverse]) (by simp)
          (by simp [singles]) (by rw [whisk_foamCell]; simp)
      · exact finish p' (p' ++ q') (Gen.lcounit i) q' (hlcounit i)
          (gen_lcounit_mem_cells lam p' i q') (by simp [singles, Step.reverse]) (by simp)
          (by simp [singles]) (by rw [whisk_foamCell]; simp)
    | rungDot p' a ha q' =>
      obtain rfl : p = p' ++ [a] ++ q' :=
        map_single_injective (hp.symm.trans (by simp [singles]))
      obtain ⟨s, i⟩ := a
      obtain rfl : s = 1 := ha
      exact finish p' (p' ++ [(1, i)] ++ q') (KacMoody.Gen.dot i) q' (hdot i)
        (gen_dot_mem_cells lam p' i q') (by simp [singles]) (by simp [singles])
        (by simp [singles]) (by rw [whisk_foamCell]; simp)
    | pass p' a b ha hb q' =>
      obtain rfl : p = p' ++ [a, b] ++ q' :=
        map_single_injective (hp.symm.trans (by simp [singles]))
      obtain ⟨s, i⟩ := a
      obtain ⟨t, j⟩ := b
      obtain rfl : s = 1 := ha
      obtain rfl : t = 1 := hb
      exact finish p' (p' ++ [(1, j), (1, i)] ++ q') (KacMoody.Gen.cross i j) q' (hcross i j)
        (gen_cross_mem_cells lam p' i j q') (by simp [singles]) (by simp [singles])
        (by simp [singles]) (by rw [whisk_pass]; simp)

include hR

/-- **The endomorphisms of a trivial ladder are decorations.** -/
theorem bottom_of_translation (C₀ : QuantumGroup.CartanDatum (Fin (m - 1)))
    (hα : ∀ i j, h i (α j) = C₀.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C₀.pairing i i, C₀.pairing j j] (Q i j)
        (-(2 * C₀.pairing i j)))
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C₀.cartan i j).toNat)))
    {x : Option (Labels m)} {lam : X} (hx : C lam x) {f : Cell m}
    (hf : f ∈ foamCells x [] []) : Bottom x f := by
  refine bottom_of_mem_cells (fun υ hυ => ?_) hf
  rcases exists_cellTranslate_of_upward θ hC hθ hdot hcross hunit hcounit hlunit hlcounit hx hυ
    with h' | h'
  · exact .ideal h'
  obtain ⟨q, hq, ρ, hρ, hρ'⟩ := h' [] rfl
  obtain rfl : q = [] := by simpa [singles] using hq.symm
  refine Generated.congr hρ' ?_
  set T := cellTranslate Rung.act Rung.single θ x with hT
  set R := fun (lam : X) (u v : List (Letter (Fin (m - 1)))) =>
    coreRel ℤ α Q lam u v ∪ extendedRel ℤ α h c lam u v with hRdef
  let P : Hom₂ ℤ (KacMoody.act α) (KacMoody.Gen.reg leftReg) (KacMoody.Gen.dom leftDom)
      (KacMoody.Gen.cod leftCod) R lam [] [] → Prop := fun ξ =>
    ∃ ρ hρ, ξ = Hom₂.mk R ρ hρ ∧ Bottom x (T ρ)
  -- a dotted bubble is the foam bubble up to sign
  have bubble : ∀ (G H K : X → KacMoody.Gen (Fin (m - 1)) X (LeftGen (Fin (m - 1)) X))
      (ud vd : List (Step m)) (a : Step m) {lo hi : List (Rung m)} (d : Piece m lo hi) (n : ℕ),
      (∀ mu y, C mu y → ∃ r : ℤˣ, θ (G mu) y - (r : ℤ) • foamCell y [] (.create a) [] ∈
        foamIdeal y [] [.single a, .single a.reverse]) →
      (∀ mu y, C mu y → ∃ r : ℤˣ, θ (K mu) y - (r : ℤ) • foamCell y [] (.annihilate a) [] ∈
        foamIdeal y [.single a, .single a.reverse] []) →
      (∀ mu y, C mu y → ∃ r : ℤˣ, θ (H mu) y - (r : ℤ) • foamCell y [] d [] ∈
        foamIdeal y d.dom d.cod) →
      singles ud ++ d.dom ++ singles vd = [.single a, .single a.reverse] →
      singles ud ++ d.cod ++ singles vd = [.single a, .single a.reverse] →
      Bottom x (foamCell x [] (.create a) [] * foamCell x (singles ud) d (singles vd) ^ n *
        foamCell x [] (.annihilate a) []) →
      Bottom x (T (KacMoody.gen ℤ α lam [] G [] * KacMoody.gen ℤ α lam ud H vd ^ n *
        KacMoody.gen ℤ α lam [] K [])) := by
    intro G H K ud vd a _ _ d n hG hK hH hdom hcod hB
    obtain ⟨r₁, h₁⟩ := exists_cellTranslate_gen θ hC hx [] G [] (s := []) (t := _)
      (e := fun y => foamCell y [] (.create a) []) hG
    obtain ⟨r₂, h₂⟩ := exists_cellTranslate_gen θ hC hx ud H vd
      (e := fun y => foamCell y [] d []) hH
    obtain ⟨r₃, h₃⟩ := exists_cellTranslate_gen θ hC hx [] K [] (t := [])
      (e := fun y => foamCell y [] (.annihilate a) []) hK
    rw [whisk_foamCell] at h₁ h₂ h₃
    simp only [singles, List.map_nil, List.nil_append, List.append_nil] at h₁ h₃
    simp only [List.append_nil, hdom, hcod] at h₂
    set C₁ := foamCell x [] (.create a) []
    set D := foamCell x (singles ud) d (singles vd)
    set K₁ := foamCell x [] (.annihilate a) []
    have hC₁ : C₁ ∈ foamCells x [] [.single a, .single a.reverse] := foamCell_mem_of_eq rfl rfl
    have hD : D ∈ foamCells x [.single a, .single a.reverse] [.single a, .single a.reverse] :=
      foamCell_mem_of_eq hdom hcod
    have hK₁ : K₁ ∈ foamCells x [.single a, .single a.reverse] [] := foamCell_mem_of_eq rfl rfl
    rw [map_mul, map_mul, map_pow]
    set C' := T (KacMoody.gen ℤ α lam [] G [])
    set D' := T (KacMoody.gen ℤ α lam ud H vd)
    set K' := T (KacMoody.gen ℤ α lam [] K [])
    have hC' : C' ∈ foamCells x [] [.single a, .single a.reverse] := by
      rw [show C' = (C' - (r₁ : ℤ) • C₁) + (r₁ : ℤ) • C₁ by abel]
      exact add_mem (ideal_le_cells _ _ _ h₁) (Submodule.smul_mem _ _ hC₁)
    have hD' : D' ∈ foamCells x [.single a, .single a.reverse] [.single a, .single a.reverse] := by
      rw [show D' = (D' - (r₂ : ℤ) • D) + (r₂ : ℤ) • D by abel]
      exact add_mem (ideal_le_cells _ _ _ h₂) (Submodule.smul_mem _ _ hD)
    have hK' : K' ∈ foamCells x [.single a, .single a.reverse] [] := by
      rw [show K' = (K' - (r₃ : ℤ) • K₁) + (r₃ : ℤ) • K₁ by abel]
      exact add_mem (ideal_le_cells _ _ _ h₃) (Submodule.smul_mem _ _ hK₁)
    have hpow : D' ^ n - ((r₂ : ℤ) • D) ^ n ∈
        foamIdeal x [.single a, .single a.reverse] [.single a, .single a.reverse] := by
      clear hB
      induction n with
      | zero => simp
      | succ n ih =>
        have key : ∀ a b A B : Cell m, a * b - A * B = (a - A) * b + A * (b - B) :=
          fun a b A B => by noncomm_ring
        rw [pow_succ, pow_succ, key]
        exact add_mem (mul_mem_ideal_of_mem_cells ih hD')
          (mul_mem_ideal_of_mem_cells' (pow_mem_cells (Submodule.smul_mem _ _ hD) n) h₂)
    refine Generated.congr ?_ (hB.smul ((r₁ : ℤ) * (r₂ : ℤ) ^ n * (r₃ : ℤ)))
    have key : ∀ a b c A B E : Cell m, a * b * c - A * B * E =
        (a - A) * (b * c) + A * (b - B) * c + A * B * (c - E) := fun a b c A B E => by noncomm_ring
    rw [show ((r₁ : ℤ) * (r₂ : ℤ) ^ n * (r₃ : ℤ)) • (C₁ * D ^ n * K₁) =
      ((r₁ : ℤ) • C₁) * ((r₂ : ℤ) • D) ^ n * ((r₃ : ℤ) • K₁) by
        simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]; ring_nf, key]
    have hC₁r := Submodule.smul_mem (foamCells x [] [.single a, .single a.reverse]) (r₁ : ℤ) hC₁
    exact add_mem (add_mem
      (mul_mem_ideal_of_mem_cells h₁ (mul_mem_cells (pow_mem_cells hD' n) hK'))
      (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hC₁r hpow) hK'))
      (mul_mem_ideal_of_mem_cells'
        (mul_mem_cells hC₁r (pow_mem_cells (Submodule.smul_mem _ _ hD) n)) h₃)
  have hP : P (Hom₂.mk R ρ hρ) := by
    refine endId_induction_U c C₀ hα hQ0 hQ hQsymm ht P
      ⟨1, one_mem_cells _ _, rfl, by rw [map_one]; exact .one []⟩ ?_ ?_ ?_ ?_ ?_ _
    · rintro _ _ ⟨σ, hσ, rfl, h₁⟩ ⟨τ, hτ, rfl, h₂⟩
      exact ⟨σ + τ, add_mem hσ hτ, rfl, by rw [map_add]; exact h₁.add h₂⟩
    · rintro r _ ⟨σ, hσ, rfl, h₁⟩
      exact ⟨r • σ, Submodule.smul_mem _ r hσ, rfl, by rw [map_zsmul]; exact h₁.smul r⟩
    · rintro _ _ ⟨σ, hσ, rfl, h₁⟩ ⟨τ, hτ, rfl, h₂⟩
      exact ⟨σ * τ, mul_mem_cells hσ hτ, Hom₂.comp_mk hσ hτ, by rw [map_mul]; exact h₁.mul h₂⟩
    · intro i n
      exact ⟨_, bubbleCW_mem_cells lam i n, rfl, bubble (Gen.lunit i) (KacMoody.Gen.dot i)
        (KacMoody.Gen.counit i) [] [(-1, i)] (1, i) (.rungDot (1, i)) n
        (hlunit i) (hcounit i) (hdot i) rfl rfl (bottom_bubble (1, i) n)⟩
    · intro i n
      exact ⟨_, bubbleCCW_mem_cells lam i n, rfl, bubble (KacMoody.Gen.unit i)
        (KacMoody.Gen.dot i) (Gen.lcounit i) [(-1, i)] [] (-1, i) (.rungDot (1, i)) n
        (hunit i) (hlcounit i) (hdot i) rfl rfl (bottom_bubble_reverse (-1, i) n)⟩
  obtain ⟨σ, hσ, e, hB⟩ := hP
  have hd := cellTranslate_mem_ideal hC hθ hR hx (Hom₂.mk_eq_mk_iff.1 e)
  rw [map_sub] at hd
  exact Generated.congr hd hB

end FoamCat.Sl2
