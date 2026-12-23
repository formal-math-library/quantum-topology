/-
Closed sets become normal crossings divisors on weighted blow-ups.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.BlowUpReflection
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Step
import Mathlib.RingTheory.Nullstellensatz

/-!
# Principalisation

Weighted blow-ups with even weights make the preimage of a closed set a union of mirrors, the sets
of fixed points of reflections in the torus.  Mirrors cross each other normally.

## Main definitions

* `FurtherNotions.WeightFiltration.Stage.HasMirrors X Z R`: outside the zeros of the equations of the
  stage `X` the preimage of `Z` is the union of the mirrors of the elements of `R`.

## Main results

* `FurtherNotions.WeightFiltration.Stage.HasMirrors.exists_principal`
-/

open LaurentPolynomial

namespace FurtherNotions.WeightFiltration

namespace Stage

variable {κ : Type} {d : ℕ}

/-- The elements `ρ` of the set `R` are reflections of the stage `X`, and the preimage of `Z`
consists of their fixed points and of the zeros of the equations. -/
structure HasMirrors (X : Stage κ d) (Z : Set (κ → ℂ)) (R : Set (Fin X.rank → ℂˣ)) : Prop where
  finite : R.Finite
  mul_self : ∀ ρ ∈ R, ρ * ρ = 1
  isReflectionAt : ∀ ρ ∈ R, ∀ φ ∈ X.points, (∀ a, φ (X.act ρ a) = φ a) →
    IsReflectionAt (X.act ρ) φ
  mem_iff : ∀ φ ∈ X.points, (fun k => φ (X.coord (X.base k))) ∈ Z ↔
    φ ∈ X.zeros ∨ ∃ ρ ∈ R, ∀ a, φ (X.act ρ a) = φ a

/-- Elements of order two of the torus act by involutions. -/
theorem act_act (X : Stage κ d) {ρ : Fin X.rank → ℂˣ} (hρ : ρ * ρ = 1) (a : X.ring) :
    X.act ρ (X.act ρ a) = a := by
  have h := X.act_comp_act_inv ρ
  rw [← eq_inv_of_mul_eq_one_left hρ] at h
  exact DFunLike.congr_fun h a

section blowUp

variable {X : Stage κ d} {G : Finset (X.ring × ℕ)} {hG : ∀ p ∈ G, 0 < p.2}
  {χ : G → Fin X.rank → ℤ} {hχ : ∀ p : G, p.1.1 ∈ X.weightSpace (χ p)} {N : ℕ}
  {hchart : ∀ ψ : blowUpRing (G : Set (X.ring × ℕ)) →ₐ[ℂ] ℂ,
    ψ.comp (IsScalarTower.toAlgHom ℂ X.ring _) ∈ X.points →
    (∃ p : G, ψ (X.blowUpCoord G (.inr (some p))) ≠ 0) →
      ∃ n ≤ X.rank + 1 + d, ∃ x : Fin n → blowUpRing (G : Set (X.ring × ℕ)), IsChart ψ x}

/-- The action of the torus on the functions on a weighted blow-up. -/
theorem act_blowUp (ρ : Fin X.rank → ℂˣ) (c : ℂˣ) :
    (X.blowUp G hG χ hχ N hchart).act (Fin.snoc (α := fun _ => ℂˣ) ρ c) =
      blowUpAct (fun p hp => ⟨_, hχ ⟨p, hp⟩⟩) ρ c :=
  congr_arg₂ (blowUpAct (fun p hp => ⟨_, hχ ⟨p, hp⟩⟩)) (by ext j; simp) (Fin.snoc_last _ _)

/-- Where `T` does not vanish, the fixed points of an element of the torus on a weighted blow-up are
those on the stage. -/
theorem forall_apply_blowUpAct_iff (h : ∀ p ∈ G, ∃ χ, p.1 ∈ X.weightSpace χ)
    {ψ : blowUpRing (G : Set (X.ring × ℕ)) →ₐ[ℂ] ℂ} (hψ : ψ (X.blowUpCoord G (.inr none)) ≠ 0)
    (ρ : Fin X.rank → ℂˣ) :
    (∀ x, ψ (blowUpAct h ρ 1 x) = ψ x) ↔
      ∀ a, ψ.comp (IsScalarTower.toAlgHom ℂ X.ring _) (X.act ρ a) =
        ψ.comp (IsScalarTower.toAlgHom ℂ X.ring _) a := by
  have hC : ∀ a, blowUpAct h ρ 1 (algebraMap _ _ a) = algebraMap _ _ (X.act ρ a) := fun a =>
    Subtype.ext (laurentAct_C _ _ _)
  have hT : blowUpAct h ρ 1 (X.blowUpCoord G (.inr none)) = X.blowUpCoord G (.inr none) :=
    Subtype.ext <| (laurentAct_T _ _ _).trans <| by simp [blowUpCoord]
  refine ⟨fun H a => ?_, fun H => ?_⟩
  · have := H (algebraMap _ _ a)
    rwa [hC] at this
  · have key : ψ.comp (blowUpAct h ρ 1) = ψ := by
      refine AlgHom.ext_of_adjoin_eq_top (X.adjoin_blowUpCoord G) ?_
      rintro _ ⟨i | _ | p, rfl⟩
      · exact (congr_arg ψ (hC _)).trans (H _)
      · exact congr_arg ψ hT
      · refine mul_left_cancel₀ (pow_ne_zero p.1.2 hψ) ?_
        rw [← map_pow, ← map_mul, X.blowUpCoord_pow_mul, ← hT, map_pow, AlgHom.comp_apply,
          ← map_pow, ← map_mul, ← map_pow, ← map_mul, X.blowUpCoord_pow_mul, hC]
        exact H _
    exact DFunLike.congr_fun key

/-- Elements of order two of a torus and of a further factor make an element of order two. -/
theorem snoc_mul_self {n : ℕ} {ρ : Fin n → ℂˣ} {c : ℂˣ} (hρ : ρ * ρ = 1) (hc : c * c = 1) :
    Fin.snoc (α := fun _ => ℂˣ) ρ c * Fin.snoc (α := fun _ => ℂˣ) ρ c = 1 := by
  ext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa using congr_arg Units.val hc
  · simpa using congr_arg Units.val (congr_fun hρ j)

/-- The mirrors of a stage and the exceptional divisor are the mirrors of a weighted blow-up with
even weights. -/
theorem HasMirrors.blowUp {Z : Set (κ → ℂ)} {R : Set (Fin X.rank → ℂˣ)} (h : X.HasMirrors Z R)
    (heven : ∀ p ∈ G, Even p.2)
    (hD : ∀ ψ : blowUpRing (G : Set (X.ring × ℕ)) →ₐ[ℂ] ℂ,
      ψ.comp (IsScalarTower.toAlgHom ℂ X.ring _) ∈ X.points →
        ∃ D : Derivation ℂ (blowUpRing (G : Set (X.ring × ℕ))) _,
          ψ (D (X.blowUpCoord G (.inr none))) ≠ 0)
    (heqs : ∀ h ∈ X.eqs, C h * T (-N) ∈ blowUpRing (G : Set (X.ring × ℕ)))
    (hzeros : ∀ φ ∈ X.points, (∀ p ∈ G, φ p.1 = 0) → φ ∈ X.zeros) :
    (X.blowUp G hG χ hχ N hchart).HasMirrors Z
      (insert (Fin.snoc (α := fun _ => ℂˣ) 1 (-1))
        ((fun ρ => Fin.snoc (α := fun _ => ℂˣ) ρ 1) '' R)) := by
  have hact : ∀ p ∈ G, ∃ χ, p.1 ∈ X.weightSpace χ := fun p hp => ⟨_, hχ ⟨p, hp⟩⟩
  have hneg : ∀ x : blowUpRing (G : Set (X.ring × ℕ)),
      (blowUpAct hact 1 (-1) x : X.ring[T;T⁻¹]) =
        laurentAct (AlgHom.id ℂ X.ring) (-1) x := fun x => by
    have : X.act 1 = AlgHom.id ℂ X.ring := AlgHom.ext X.act_one
    rw [← this]
    rfl
  refine ⟨(h.finite.image _).insert _, ?_, ?_, ?_⟩
  · rintro _ (rfl | ⟨ρ, hρ, rfl⟩)
    · exact snoc_mul_self (one_mul 1) (by simp)
    · exact snoc_mul_self (h.mul_self ρ hρ) (one_mul 1)
  · rintro _ (rfl | ⟨ρ, hρ, rfl⟩) (ψ : blowUpRing (G : Set (X.ring × ℕ)) →ₐ[ℂ] ℂ) hψ hψρ
    · rw [act_blowUp]
      obtain ⟨D, hD⟩ := hD ψ ((mem_points_blowUp hchart).1 hψ).1
      exact isReflectionAt_neg heven hneg hD
    · rw [act_blowUp] at hψρ ⊢
      have key : ∀ ψ : blowUpRing (G : Set (X.ring × ℕ)) →ₐ[ℂ] ℂ,
          ψ ∈ (X.blowUp G hG χ hχ N hchart).points → ψ (X.blowUpCoord G (.inr none)) ≠ 0 →
          (∀ x, ψ (blowUpAct hact ρ 1 x) = ψ x) → IsReflectionAt (blowUpAct hact ρ 1) ψ :=
        fun ψ hψ hψT hψρ => IsReflectionAt.blowUp_of_ne_zero G.finite_toSet
          (X.act_act (h.mul_self ρ hρ)) (fun _ => rfl) hψT <|
          h.isReflectionAt ρ hρ _ ((mem_points_blowUp hchart).1 hψ).1
            ((forall_apply_blowUpAct_iff hact hψT ρ).1 hψρ)
      by_cases hψT : ψ (X.blowUpCoord G (.inr none)) = 0
      · have hσ := (X.blowUp G hG χ hχ N hchart).act_act
          (snoc_mul_self (h.mul_self ρ hρ) (one_mul 1))
        rw [act_blowUp] at hσ
        obtain ⟨n, -, x, hx⟩ := (X.blowUp G hG χ hχ N hchart).exists_isChart ψ hψ
        obtain ⟨E, hE⟩ := hD ψ ((mem_points_blowUp hchart).1 hψ).1
        obtain ⟨g, hg, hg'⟩ := exists_forall_mem_points _ hψ
        exact hx.isReflectionAt hσ hψρ (t := X.blowUpCoord G (.inr none))
          (Subtype.ext <| (laurentAct_T _ _ _).trans <| by simp [blowUpCoord]) hψT hE hg
          fun ψ' h1 h2 h3 => key ψ' (hg' ψ' h1) h2 h3
      · exact key ψ hψ hψT hψρ
  · intro (ψ : blowUpRing (G : Set (X.ring × ℕ)) →ₐ[ℂ] ℂ) hψ
    obtain ⟨hφ, p, hp⟩ := (mem_points_blowUp hchart).1 hψ
    have hfix : (∃ ρ ∈ insert (Fin.snoc (α := fun _ => ℂˣ) 1 (-1))
        ((fun ρ => Fin.snoc (α := fun _ => ℂˣ) ρ 1) '' R),
        ∀ x, ψ ((X.blowUp G hG χ hχ N hchart).act ρ x) = ψ x) ↔
        ψ (X.blowUpCoord G (.inr none)) = 0 ∨ ∃ ρ ∈ R, ∀ x, ψ (blowUpAct hact ρ 1 x) = ψ x := by
      rw [Set.exists_mem_insert, Set.exists_mem_image, act_blowUp]
      simp_rw [act_blowUp]
      exact or_congr_left (forall_apply_neg_iff heven hneg)
    refine (h.mem_iff _ hφ).trans (Iff.trans ?_ (or_congr_right hfix.symm))
    by_cases hψT : ψ (X.blowUpCoord G (.inr none)) = 0
    · refine iff_of_true (.inl (hzeros _ hφ fun p hp => ?_)) (.inr (.inl hψT))
      change ψ (algebraMap X.ring _ p.1) = 0
      rw [← X.blowUpCoord_pow_mul G ⟨p, hp⟩, map_mul, map_pow, hψT, zero_pow (hG p hp).ne',
        zero_mul]
    · rw [or_iff_right hψT]
      have hT : ∀ {a} {y : blowUpRing (G : Set (X.ring × ℕ))}, (y : X.ring[T;T⁻¹]) = C a * T (-N) →
          ψ (X.blowUpCoord G (.inr none)) ^ N * ψ y =
            ψ.comp (IsScalarTower.toAlgHom ℂ X.ring _) a := fun {a y} hy => by
        rw [← map_pow, ← map_mul]
        exact congr_arg ψ ((T_pow_mul_eq_iff (T_mem_blowUpRing _)).2 hy)
      refine or_congr ⟨fun hz => (mem_zeros_blowUp hchart).2 ⟨hφ, ⟨p, hp⟩, fun a ha y hy => ?_⟩,
        fun hz => ⟨hφ, fun a ha => ?_⟩⟩ (exists_congr fun ρ => and_congr_right fun _ =>
          (forall_apply_blowUpAct_iff hact hψT ρ).symm)
      · exact (mul_eq_zero.1 ((hT hy).trans (hz.2 a ha))).resolve_left (pow_ne_zero _ hψT)
      · rw [← hT (y := ⟨_, heqs a ha⟩) rfl,
          ((mem_zeros_blowUp hchart).1 hz).2.2 a ha ⟨_, heqs a ha⟩ rfl, mul_zero]

/-- The points of a stage where not all members of `G` vanish come from the blow-up. -/
theorem mem_pointImage_blowUp {φ : X.ring →ₐ[ℂ] ℂ} (hφ : φ ∈ X.points) {p : X.ring × ℕ} (hp : p ∈ G)
    (hφp : φ p.1 ≠ 0) :
    (fun k => φ (X.coord (X.base k))) ∈ (X.blowUp G hG χ hχ N hchart).pointImage := by
  obtain ⟨ψ, hψ⟩ := exists_algHom_blowUpRing (G : Set (X.ring × ℕ)) φ
  have hψφ : ψ.comp (IsScalarTower.toAlgHom ℂ X.ring _) = φ := AlgHom.ext fun a =>
    hψ _ a 0 (by simp)
  exact ⟨ψ, (mem_points_blowUp hchart).2 ⟨hψφ ▸ hφ, ⟨p, hp⟩, by rwa [hψ _ p.1 _ rfl]⟩,
    funext fun k => DFunLike.congr_fun hψφ _⟩

end blowUp

/-- **Principalisation.**  Over a stage with mirrors there is one on which the preimage of `Z`
consists of mirrors only.  Outside `Z` its image is the same. -/
theorem HasMirrors.exists_principal {Z : Set (κ → ℂ)} {X : Stage κ d} {R : Set (Fin X.rank → ℂˣ)}
    (h : X.HasMirrors Z R) : ∃ (X' : Stage κ d) (R' : Set (Fin X'.rank → ℂˣ)),
      X'.HasMirrors Z R' ∧ X'.zeros = ∅ ∧ X'.pointImage ⊆ X.pointImage ∧
        X.pointImage \ Z ⊆ X'.pointImage := by
  induction X using induction with
  | h X ih =>
    by_cases hX : X.zeros.Nonempty
    · obtain ⟨G, hG, χ, hχ, N, hchart, heven, hD, heqs, hzeros, -, hlt⟩ := exists_blowUp hX
      obtain ⟨X', R', h', hX', hle, hsub⟩ := ih _ hlt (h.blowUp heven hD heqs hzeros)
      refine ⟨X', R', h', hX', hle.trans ?_, ?_⟩
      · rintro _ ⟨ψ, hψ, rfl⟩
        exact ⟨_, ((mem_points_blowUp hchart).1 hψ).1, rfl⟩
      · rintro _ ⟨⟨φ, hφ, rfl⟩, hφZ⟩
        obtain ⟨p, hp, hφp⟩ : ∃ p ∈ G, φ p.1 ≠ 0 := by
          by_contra! hcon
          exact hφZ ((h.mem_iff φ hφ).2 (.inl (hzeros φ hφ hcon)))
        exact hsub ⟨mem_pointImage_blowUp hφ hp hφp, hφZ⟩
    · exact ⟨X, R, h, Set.not_nonempty_iff_eq_empty.1 hX, subset_rfl, Set.sdiff_subset⟩

/-- The equations of a stage can be exchanged for those of a closed cone in the projective space. -/
theorem exists_hasMirrors (Y : Stage κ d) {Z : Set (κ → ℂ)} (hZ : IsZariskiClosed (insert 0 Z))
    (hZ' : ∀ x ∈ Z, ∀ c : ℂˣ, (c : ℂ) • x ∈ Z) :
    ∃ X : Stage κ d, X.pointImage = Y.pointImage ∧ X.HasMirrors Z ∅ := by
  let f : MvPolynomial κ ℂ →ₐ[ℂ] Y.ring := MvPolynomial.aeval fun k => Y.coord (Y.base k)
  have hf : ∀ (φ : Y.ring →ₐ[ℂ] ℂ) F,
      φ (f F) = MvPolynomial.aeval (fun k => φ (Y.coord (Y.base k))) F := fun φ F => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hact : ∀ t, (MvPolynomial.vanishingIdeal ℂ Z).map f ≤
      ((MvPolynomial.vanishingIdeal ℂ Z).map f).comap (Y.act t) := fun t => by
    obtain ⟨c, hc⟩ : ∃ c : ℂˣ, ∀ k, ∏ j, t j ^ Y.weight (Y.base k) j = c := by
      obtain hκ | ⟨⟨k₀⟩⟩ := isEmpty_or_nonempty κ
      · exact ⟨1, fun k => hκ.elim k⟩
      · exact ⟨_, fun k => by rw [Y.weight_base k k₀]⟩
    refine Ideal.map_le_iff_le_comap.2 fun F hF => ?_
    have h1 : Y.act t (f F) = f (MvPolynomial.aeval (fun k => (c : ℂ) • MvPolynomial.X k) F) := by
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
        MvPolynomial.comp_aeval]
      simp only [Y.act_coord, hc, map_smul, f, MvPolynomial.aeval_X]
    rw [Ideal.mem_comap, Ideal.mem_comap, h1]
    refine Ideal.mem_map_of_mem f fun x hx => ?_
    have h2 : (fun k => MvPolynomial.aeval x ((c : ℂ) • MvPolynomial.X k : MvPolynomial κ ℂ)) =
        (c : ℂ) • x := by
      ext k
      simp
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, h2]
    exact hF _ (hZ' x hx c)
  refine ⟨{ Y with
    eqs := (MvPolynomial.vanishingIdeal ℂ Z).map f
    act_mem_eqs := hact }, rfl, Set.finite_empty, by simp, by simp,
    fun (φ : Y.ring →ₐ[ℂ] ℂ) hφ => ?_⟩
  simp only [Set.mem_empty_iff_false, false_and, exists_false, or_false]
  refine ⟨fun h => ⟨hφ, fun g hg => ?_⟩, fun h => ?_⟩
  · refine (Ideal.map_le_iff_le_comap.2 fun F hF => ?_ :
      (MvPolynomial.vanishingIdeal ℂ Z).map f ≤ RingHom.ker φ) hg
    exact (hf φ F).trans (hF _ h)
  · obtain ⟨P, hP⟩ := hZ
    refine ((hP _).2 fun p hp => ?_).resolve_left fun h0 => ?_
    · have h1 := h.2 (f p) (Ideal.mem_map_of_mem f fun x hx => (hP x).1 (.inr hx) p hp)
      exact (hf φ p).symm.trans h1
    · obtain ⟨j, hj⟩ := Y.exists_block_eq
      obtain ⟨i, hi, hφi⟩ := hφ j
      obtain ⟨k, rfl⟩ := hj.le hi
      exact hφi (congr_fun h0 k)

end Stage

end FurtherNotions.WeightFiltration
