/-
Discs without negative punctures and reflections of the knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.CommonDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.KeptOperators
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.Turns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.HalfTurns

/-!
# Constants of the differential and reflections of the knot

A reflection of a knot carries the discs for an almost complex structure to those for the image of
the structure, and it reverses one of the two turns of their boundaries.  If the ends of a chord are
half a turn apart, then this changes the parity of the exponent of `λ` or `μ` of the discs without
negative punctures.  So the constants of the two differentials are opposite if `λ` or `μ` is `-1`.

## Main definition

* `KnotContact.KnotIsometry.Reverses σ N l`: the symmetry `σ` reverses the angle `l`.

## Main result

* `KnotContact.KnotIsometry.Reverses.signMap_constant`
-/

open ComplementaryLemmas (lineWord lineWord_eq_prod)
open Filter Topology

noncomputable section

namespace KnotContact

open Thin (signMap signMap_single)

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space}

/-- The constant of a sum over classes of discs comes from the discs without negative punctures. -/
private theorem IsSumOverClasses.constant {counted : ConeDisc K J → Prop}
    {value : ConeDisc K J → ℤˣ → (Fin 3 → ℤ) → Prop}
    {x : FreeAlgebra Coefficient (ReebChord K)}
    (h : IsSumOverClasses counted ConeDisc.IsSame value lineWord x) :
    IsSumOverClasses (fun D => counted D ∧ D.arity = 0) ConeDisc.IsSame value
      (fun _ => (1 : Coefficient)) (wordCoeff [] x) := by
  have h1 (D : ConeDisc K J) : List.ofFn D.negative = [] ↔ D.arity = 0 := List.ofFn_eq_nil_iff
  obtain ⟨_, _, rfl, ⟨n, D, σ, m, hD, hinj, hall, rfl⟩, _, E, τ, k, hE, -, -, rfl⟩ :=
    h.exists_add (fun D => D.arity = 0) fun D E hDE => by rw [← h1, hDE.ofFn_negative_eq, h1]
  refine ⟨n, D, σ, m, hD, hinj, hall, ?_⟩
  simp only [map_add, map_sum, map_smul, lineWord_eq_prod, wordCoeff_prod, h1,
    (hD _).1.2, (hE _).1.2]
  simp

namespace KnotIsometry

variable {σ : KnotSymmetry K} {l : Fin 2}

/-- The symmetry reverses the angle with the number `l` on the conormal torus and keeps the other
one, up to constants. -/
def Reverses (σ : KnotSymmetry K) (N : ℝ → Space) (l : Fin 2) : Prop :=
  ∃ a : Fin 2 → ℝ, ∀ v : Fin 2 → ℝ, let w := Pi.mulSingle l (-1) * v + a
    σ.lift (torusPoint K N (v 0) (v 1)) = torusPoint K N (w 0) (w 1)

/-- The turns of the image of a disc. -/
private theorem Reverses.turns (h : σ.Reverses N l) {D : ConeDisc K J} {α : Fin 2 → ℝ}
    (hD : D.Turns N α) : (σ.disc D).Turns N (Pi.mulSingle l (-1) * α) := by
  obtain ⟨h0, f, top, bot, hf, hfD, ht, hb, rfl⟩ := hD
  obtain ⟨a, ha⟩ := h
  have hA : Continuous fun v : Fin 2 → ℝ => Pi.mulSingle l (-1) * v + a := by fun_prop
  refine ⟨h0, _, _, _, hA.comp hf, fun s => ?_, (hA.tendsto top).comp ht, (hA.tendsto bot).comp hb,
    by ring⟩
  exact (ha (f s)).symm.trans ((congrArg σ.lift (hfD s)).trans
    (Prod.ext rfl (by simp [lift_apply, direction, disc])))

/-- The exponents of the image of a disc without negative punctures, if the ends of its chord are
half a turn apart. -/
private theorem Reverses.prod_eq (h : σ.Reverses N l) {hN : IsSeifertNormal K N}
    {path : ∀ c, FramedPath K N c} {D : ConeDisc K J} (h0 : D.arity = 0)
    (hc : σ.chord D.positive = D.positive)
    (hl : ∃ q : ℤ, (path D.positive).jump l.castSucc = (2 * q + 1) * Real.pi) {m k : Fin 3 → ℤ}
    (hm : D.HasFramedWeight hN path m) (hk : (σ.disc D).HasFramedWeight hN path k)
    (u : Fin 2 → ℤˣ) :
    ∏ i, u i ^ k i.castSucc = u l * ∏ i, u i ^ m i.castSucc := by
  obtain ⟨q, hq⟩ := hl
  have h1 := hk.turns h0
  rw [show (σ.disc D).positive = D.positive from hc] at h1
  have hpi := Real.pi_ne_zero
  have h3 (i : Fin 2) : u i ^ k i.castSucc = (if i = l then u l else 1) * u i ^ m i.castSucc := by
    have h4 := congrFun (h1.eq hN (h.turns (hm.turns h0))) i
    rw [Pi.mul_apply, Pi.mulSingle_apply] at h4
    split_ifs at h4 ⊢ with hi
    · subst hi
      have h5 : (k i.castSucc : ℝ) = 2 * (-q - m i.castSucc) - 1 + m i.castSucc := by
        rw [hq] at h4
        exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi) (by linear_combination h4)
      rw [show k i.castSucc = 2 * (-q - m i.castSucc) - 1 + m i.castSucc by exact_mod_cast h5,
        zpow_add, zpow_sub, zpow_mul]
      rcases Int.units_eq_one_or (u i) with hu | hu <;> simp [hu]
    · have h5 : (k i.castSucc : ℝ) = m i.castSucc :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi) (by linear_combination h4)
      rw [show k i.castSucc = m i.castSucc by exact_mod_cast h5, one_mul]
  simp only [h3, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

open ContactCurves.ConormalDGA in
/-- **The constants of a chord that a reflection fixes**, for a structure and its image, at the
signs `λ` and `μ` and at `U = 1`. -/
theorem Reverses.signMap_constant (h : σ.Reverses N l) {hN : IsSeifertNormal K N}
    {path : ∀ c, FramedPath K N c} {cap : ∀ c : ReebChord K, FramedCapping J c}
    {cap' : ∀ c : ReebChord K, FramedCapping (σ.carry J) c} {c : ReebChord K}
    (hc : σ.chord c = c) (hcap : (cap' c).toEndOperator = (cap c).toEndOperator)
    (hσ : σ.Keeps (cap c).toEndOperator)
    (hl : ∃ q : ℤ, (path c).jump l.castSucc = (2 * q + 1) * Real.pi)
    {x x' : FreeAlgebra Coefficient (ReebChord K)}
    (hx : IsSumOverClasses (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid)
      ConeDisc.IsSame (fun D s m => D.HasFramedSign cap s ∧ D.HasFramedWeight hN path m)
      lineWord x)
    (hx' : IsSumOverClasses (fun D : ConeDisc K (σ.carry J) => D.positive = c ∧ D.IsRigid)
      ConeDisc.IsSame (fun D s m => D.HasFramedSign cap' s ∧ D.HasFramedWeight hN path m)
      lineWord x') (u : Fin 2 → ℤˣ) :
    signMap (u 0) (u 1) (wordCoeff [] x') = u l * signMap (u 0) (u 1) (wordCoeff [] x) := by
  obtain ⟨n, D, s, m, hD, hinj, hall, hx⟩ := hx.constant
  obtain ⟨n', D', s', m', hD', hinj', hall', hx'⟩ := hx'.constant
  have hcount (D : ConeDisc K J) :
      (((σ.disc D).positive = c ∧ (σ.disc D).IsRigid) ∧ (σ.disc D).arity = 0) ↔
        (D.positive = c ∧ D.IsRigid) ∧ D.arity = 0 := by
    refine and_congr (and_congr ?_ (σ.isRigid_disc_iff D)) Iff.rfl
    exact ⟨fun h => σ.bijective_chord.1 (h.trans hc.symm), fun h => (congrArg σ.chord h).trans hc⟩
  have hsign {D : ConeDisc K J} (hDc : D.positive = c) (h0 : D.arity = 0) {s : ℤˣ}
      (hs : D.HasFramedSign cap s) : (σ.disc D).HasFramedSign cap' s := by
    subst hDc
    exact σ.hasSign_disc h0 hc hcap hσ hs
  choose j hj hs hk using fun i => hall' (σ.disc (D i)) ((hcount _).2 (hD i).1)
  have hu (m : Fin 3 → ℤ) (s : ℤˣ) : signMap (u 0) (u 1)
      (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm m) (s : ℤ)) =
        s * (∏ i, u i ^ m i.castSucc : ℤˣ) := by
    rw [signMap_single, Fin.prod_univ_two]
    rfl
  have key (i) : ((s i * ∏ a, u a ^ m' (j i) a.castSucc : ℤˣ) : ℤ) =
      u l * (s i * ∏ a, u a ^ m i a.castSucc : ℤˣ) := by
    obtain ⟨⟨⟨rfl, -⟩, h0⟩, -, h2⟩ := hD i
    rw [h.prod_eq h0 hc hl h2 (hk i) u, mul_left_comm, Units.val_mul]
  rw [hx, hx', map_sum, map_sum, Finset.mul_sum]
  simp only [smul_eq_mul, mul_one, hu, ← Units.val_mul, ← key]
  refine (sum_classes_eq (V := ℤˣ × (Fin 3 → ℤ)) (counted := fun D : ConeDisc K (σ.carry J) =>
    (D.positive = c ∧ D.IsRigid) ∧ D.arity = 0) (same := ConeDisc.IsSame)
    (value := fun D v => D.HasFramedSign cap' v.1 ∧ D.HasFramedWeight hN path v.2) isSame_trans
    (fun h h' => Prod.ext (h.1.eq h'.1) (hasFramedWeight_eq _ h.2 h'.2))
    (fun v _ => ((v.1 * ∏ i, u i ^ v.2 i.castSucc : ℤˣ) : ℤ))
    (fun _ _ => rfl) (D := fun i => σ.disc (D i)) (D' := D') (v := fun i => (s i, m' (j i)))
    (v' := fun i => (s' i, m' i))
    (fun i => ⟨(hcount _).2 (hD i).1, hsign (hD i).1.1.1 (hD i).1.2 (hD i).2.1, hk i⟩)
    (fun j => (hD' j).1) (fun i j hij => hinj i j (σ.isSame_disc_iff.1 hij)) hinj' (fun E hE => ?_)
    hall').symm
  obtain ⟨E, rfl⟩ := σ.surjective_disc E
  have hE' := (hcount _).1 hE
  obtain ⟨i, hi, h1, -⟩ := hall E hE'
  exact ⟨i, σ.isSame_disc_iff.2 hi, hsign hE'.1.1 hE'.2 h1,
    hasFramedWeight_of_isSame (σ.isSame_disc_iff.2 hi) (hk i)⟩

end KnotIsometry

end KnotContact

end
