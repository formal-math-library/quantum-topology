import Canon.GaussDiagram.Formula.LongFiniteType
import Canon.Lemmas.GaussDiagram.Goussarov.Skein
import Canon.Lemmas.GaussDiagram.Goussarov.Formula
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The singular long knot of a drawing

The chords of a drawing are the double points of a singular long knot over it, and an unfolding
that only moves the heights has the resolutions of the drawing at its corners.  So an invariant
of order at most `n` vanishes on drawings with more than `n` chords.  The diagram of a regular
long knot is a drawing without chords.

## Main results

* `GaussWord.Drawing.value_eq_zero`: the value vanishes above the order.
* `GaussWord.Drawing.exists_ofKnot`: the drawing of a long knot diagram.
-/

open scoped ContDiff
open Diagram Knot

namespace GaussWord

namespace Drawing

variable {A : Type*} [AddCommGroup A]

/-- **An invariant of order at most `n` vanishes on drawings with more than `n` chords.** -/
theorem value_eq_zero {n : ℕ} {v : LongKnot → A} (hv : LongKnot.IsVassilievOfOrderLE n v)
    (d : Drawing) (hn : n < (chd d.word).card) : d.value v = 0 := by
  classical
  set k := (chd d.word).card with hk
  have hfirst : ∀ a : chd d.word, ∃ p ∈ d.pts, ∃ q ∈ d.pts,
      p.2.name = (a : ℕ) ∧ q.2.name = (a : ℕ) ∧ p.1 < q.1 := fun a =>
    exists_first (by rw [names_eq_arr_union_chd]; exact Finset.mem_union_right _ a.2)
  choose P₀ hP₀ Q₀ hQ₀ hPa hQa hPQ using hfirst
  -- the chords in the order of their first points
  let e₀ : Fin k ≃ chd d.word := (chd d.word).equivFin.symm
  let e : Fin k ≃ chd d.word := (Tuple.sort fun j => (P₀ (e₀ j)).1).trans e₀
  have hmono : Monotone fun j => (P₀ (e j)).1 := Tuple.monotone_sort fun j => (P₀ (e₀ j)).1
  obtain ⟨p, hp, q, hq, hpa, hqa, hlt, hpP⟩ :
      ∃ (p : Fin k → ℝ × Pt) (_ : ∀ j, p j ∈ d.pts) (q : Fin k → ℝ × Pt) (_ : ∀ j, q j ∈ d.pts)
        (_ : ∀ j, (p j).2.name = (e j : ℕ)) (_ : ∀ j, (q j).2.name = (e j : ℕ))
        (_ : ∀ j, (p j).1 < (q j).1), ∀ j, p j = P₀ (e j) :=
    ⟨fun j => P₀ (e j), fun j => hP₀ _, fun j => Q₀ (e j), fun j => hQ₀ _, fun j => hPa _,
      fun j => hQa _, fun j => hPQ _, fun _ => rfl⟩
  obtain ⟨K₀, hK₀⟩ := d.exists_isLift d.stdOver
  choose b hb hbS Rb hbR using fun j : Fin k => exists_smooth_interpolation
    (d.pts.map Prod.fst).toFinset fun s => if s = (p j).1 then 1 else 0
  have hb' : ∀ j, ∀ r ∈ d.pts, b j r.1 = if r = p j then 1 else 0 := fun j r hr => by
    rw [hbS j r.1 (by simpa using ⟨r.2, hr⟩)]
    by_cases h : r = p j
    · simp [h]
    · rw [if_neg h, if_neg fun e' => h (eq_of_fst_eq hr (hp j) e')]
  have hpinj : ∀ i j, p i = p j → i = j := fun i j h => e.injective (Subtype.ext
    ((hpa i).symm.trans (h ▸ hpa j)))
  have hnames : ∀ j, ∀ r ∈ d.pts, r.2.name = (e j : ℕ) → r = p j ∨ r = q j := fun j r hr h =>
    eq_of_name (hp j) (hq j) hr (hlt j).ne ((hpa j).trans (hqa j).symm) ((hpa j).trans h.symm)
  have hchord : ∀ j, (p j).2.kind = none := fun j => by
    obtain ⟨x, hx, hxk, hxa⟩ := mem_chd.1 (e j).2
    exact (IsValid.kind_none_iff d.isValid hx (List.mem_map_of_mem (hp j))
      (hxa.trans (hpa j).symm)).1 hxk
  let s : Fin k → ℤˣ := fun j => (p j).2.sign
  let z : (Fin k → ℝ) → ℝ → ℝ := fun u t => K₀ t 2 +
    ∑ j, (K₀ (q j).1 2 - K₀ (p j).1 2 + ((s j : ℤ) : ℝ) * u j) * b j t
  have hzp : ∀ u j, z u (p j).1 = K₀ (q j).1 2 + ((s j : ℤ) : ℝ) * u j := fun u j => by
    simp only [z]
    rw [Finset.sum_eq_single j (fun i _ hi => ?_) (by simp)]
    · rw [hb' j _ (hp j), if_pos rfl]; ring
    · rw [hb' i _ (hp j), if_neg fun h => hi (hpinj i j h.symm), mul_zero]
  have hzo : ∀ u, ∀ r ∈ d.pts, (∀ j, r ≠ p j) → z u r.1 = K₀ r.1 2 := fun u r hr h => by
    simp [z, hb' _ r hr, h]
  have hzq : ∀ u j, z u (q j).1 = K₀ (q j).1 2 := fun u j => hzo u _ (hq j) fun i h => by
    have : (e i : ℕ) = e j := (hpa i).symm.trans ((congrArg (fun r => r.2.name) h).symm.trans
      (hqa j))
    obtain rfl := e.injective (Subtype.ext this)
    exact (hlt i).ne' (congrArg Prod.fst h)
  let F : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u t => !₂[d.curve t 0, d.curve t 1, z u t]
  have hF : ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => F x.1 x.2 := by
    refine contDiff_euclidean.2 fun i => ?_
    have h0 := contDiff_euclidean.1 d.contDiff
    have hK := contDiff_euclidean.1 K₀.contDiff' 2
    fin_cases i
    · simpa [F, Function.comp_def] using (h0 0).comp contDiff_snd
    · simpa [F, Function.comp_def] using (h0 1).comp contDiff_snd
    · simp only [F, z]
      refine (hK.comp contDiff_snd).add (ContDiff.sum fun j _ => ?_)
      exact (contDiff_const.add (contDiff_const.mul
        ((contDiff_apply ℝ ℝ j).comp contDiff_fst))).mul ((hb j).comp contDiff_snd)
  have hproj : ∀ u t, vertProj (F u t) = d.curve t := fun u t => by
    ext i; fin_cases i <;> simp [F, vertProj]
  have hFu : ∀ u, ContDiff ℝ ∞ (F u) := fun u => hF.comp (contDiff_const.prodMk contDiff_id)
  have hder := fun u t => deriv_ne_zero_of_vertProj d (hFu u) (hproj u) t
  obtain ⟨R₀, hR₀⟩ := K₀.eq_line'
  have hline : ∀ u t, R₀ + ∑ j, |Rb j| + |R₀| ≤ |t| → F u t = LongKnot.line t := fun u t ht => by
    have hR : R₀ ≤ |t| := by
      linarith [abs_nonneg R₀, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (Rb j)]
    have hb0 : ∀ j, b j t = 0 := fun j => hbR j t <| by
      linarith [le_abs_self (Rb j), neg_abs_le R₀,
        Finset.single_le_sum (fun i _ => abs_nonneg (Rb i)) (Finset.mem_univ j)]
    have hc : d.curve t = vertProj (LongKnot.line t) := by
      rw [← hR₀ t hR, ← hK₀.1 t]; rfl
    ext i
    fin_cases i <;> simp [F, z, LongKnot.line, hc, hb0, hR₀ t hR, vertProj]
  -- double points
  have hother : ∀ r ∈ d.pts, ∀ r' ∈ d.pts, r.2.name = r'.2.name → r.1 < r'.1 →
      (∀ j, r ≠ p j) → ∀ u, if d.stdOver r.2.name then z u r'.1 < z u r.1
        else z u r.1 < z u r'.1 := by
    intro r hr r' hr' h hlt' hne u
    rw [hzo u r hr hne, hzo u r' hr' fun j hj => ?_]
    · exact hK₀.2 r hr r' hr' h hlt'
    · rcases hnames j r hr (h.trans (hj ▸ hpa j)) with h' | h'
      · exact hne j h'
      · subst h'; subst hj
        exact absurd hlt' (not_lt.2 (hlt j).le)
  have heq : ∀ u t t', F u t = F u t' ↔ t = t' ∨ ∃ j c, u j = 0 ∧
      t = (if c then (p j).1 else (q j).1) ∧ t' = (if !c then (p j).1 else (q j).1) := by
    intro u t t'
    have hcoord : F u t = F u t' ↔ d.curve t = d.curve t' ∧ z u t = z u t' := by
      refine ⟨fun h => ⟨by rw [← hproj u, ← hproj u, h], by
        simpa [F] using congrArg (fun x => x 2) h⟩, fun ⟨h, h'⟩ => ?_⟩
      simp [F, h, h']
    by_cases hne : t = t'
    · subst hne; simp
    rw [hcoord, d.meet t t' hne]
    simp only [hne, false_or]
    constructor
    · rintro ⟨⟨r, hr, r', hr', rfl, rfl, h⟩, hz⟩
      by_cases hj : ∃ j, r = p j ∨ r' = p j
      · obtain ⟨j, hj⟩ := hj
        have hu : ∀ a b', a = p j → b' = q j → z u a.1 = z u b'.1 → u j = 0 := by
          rintro _ _ rfl rfl h'
          rw [hzp, hzq] at h'
          have : ((s j : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (s j).ne_zero
          simpa [this] using h'
        rcases hj with rfl | rfl
        · rcases hnames j r' hr' (h ▸ hpa j) with rfl | rfl
          · exact absurd rfl hne
          · exact ⟨j, true, hu _ _ rfl rfl hz, by simp, by simp⟩
        · rcases hnames j r hr (h.trans (hpa j)) with rfl | rfl
          · exact absurd rfl hne
          · exact ⟨j, false, hu _ _ rfl rfl hz.symm, by simp, by simp⟩
      · push Not at hj
        rcases lt_or_gt_of_ne hne with hlt' | hlt'
        · have := hother r hr r' hr' h hlt' (fun j => (hj j).1) u
          rw [hz] at this
          split_ifs at this <;> exact absurd this (lt_irrefl _)
        · have := hother r' hr' r hr h.symm hlt' (fun j => (hj j).2) u
          rw [hz] at this
          split_ifs at this <;> exact absurd this (lt_irrefl _)
    · rintro ⟨j, c, hu, rfl, rfl⟩
      cases c
      · exact ⟨⟨q j, hq j, p j, hp j, by simp, by simp, (hqa j).trans (hpa j).symm⟩,
          by simp [hzp, hzq, hu]⟩
      · exact ⟨⟨p j, hp j, q j, hq j, by simp, by simp, (hpa j).trans (hqa j).symm⟩,
          by simp [hzp, hzq, hu]⟩
  have hdiv : ∀ u r, deriv (F u) r 0 = deriv d.curve r 0 ∧ deriv (F u) r 1 = deriv d.curve r 1 := by
    intro u r
    have h := vertProjL.hasFDerivAt.comp_hasDerivAt r
      (((hFu u).differentiable (by simp)) r).hasDerivAt
    have he : vertProjL ∘ F u = d.curve := funext (hproj u)
    rw [he] at h
    rw [h.deriv]
    simp [vertProjL_apply, vertProj]
  have htri : ∀ u j, u j = 0 → 0 < tripleProduct (deriv (F u) (p j).1) (deriv (F u) (q j).1)
      (deriv (fun a => F (Function.update u j a) (p j).1) 0 -
        deriv (fun a => F (Function.update u j a) (q j).1) 0) := by
    intro u j _
    have hwp : deriv (fun a => F (Function.update u j a) (p j).1) 0 =
        !₂[0, 0, ((s j : ℤ) : ℝ)] := by
      have e1 : (fun a => F (Function.update u j a) (p j).1) = fun a =>
          !₂[d.curve (p j).1 0, d.curve (p j).1 1, K₀ (q j).1 2] +
            a • !₂[0, 0, ((s j : ℤ) : ℝ)] := by
        funext a
        ext i
        fin_cases i <;> simp [F, hzp]
        ring
      rw [e1]
      exact (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).deriv.trans (one_smul _ _)
    have hwq : deriv (fun a => F (Function.update u j a) (q j).1) 0 = 0 := by
      have e1 : (fun a => F (Function.update u j a) (q j).1) = fun _ =>
          !₂[d.curve (q j).1 0, d.curve (q j).1 1, K₀ (q j).1 2] := by
        funext a
        simp [F, hzq]
      rw [e1, deriv_const]
    have hs := d.sign_det _ (hp j) _ (hq j) ((hpa j).trans (hqa j).symm) (hlt j)
    simp only [firstSign, hchord j, if_neg (by simp : ¬ (none : Option Bool) = some true)] at hs
    rw [hwp, hwq, sub_zero]
    obtain ⟨e0, e1⟩ := hdiv u (p j).1
    obtain ⟨f0, f1⟩ := hdiv u (q j).1
    simp only [tripleProduct, Matrix.det_fin_three, planeDet] at hs ⊢
    simp [e0, e1, f0, f1, s] at hs ⊢
    linarith
  let S : SingularLongKnot k :=
    { toFun := F 0
      branch := fun j c => if c then (p j).1 else (q j).1
      contDiff' := hFu 0
      deriv_ne_zero' := hder 0
      eq_iff' := fun t t' => by simpa using heq 0 t t'
      branch_injective' := fun j c j' c' h => by
        have key : ∀ r ∈ d.pts, ∀ r' ∈ d.pts, r.1 = r'.1 → r.2.name = (e j : ℕ) →
            r'.2.name = (e j' : ℕ) → j = j' := fun r hr r' hr' h₁ h₂ h₃ =>
          e.injective (Subtype.ext (h₂.symm.trans ((congrArg (fun z => z.2.name)
            (eq_of_fst_eq hr hr' h₁)).trans h₃)))
        cases c <;> cases c'
        · exact ⟨key _ (hq j) _ (hq j') h (hqa j) (hqa j'), rfl⟩
        · obtain rfl := key _ (hq j) _ (hp j') h (hqa j) (hpa j')
          exact absurd h (hlt j).ne'
        · obtain rfl := key _ (hp j) _ (hq j') h (hpa j) (hqa j')
          exact absurd h (hlt j).ne
        · exact ⟨key _ (hp j) _ (hp j') h (hpa j) (hpa j'), rfl⟩
      branch_lt' := fun j => by simpa using hlt j
      branch_strictMono' := by
        refine Monotone.strictMono_of_injective (f := fun j => (p j).1) ?_ ?_
        · intro i j hij
          simpa [hpP] using hmono hij
        · exact fun i j h => hpinj i j (eq_of_fst_eq (hp i) (hp j) h)
      transversal' := fun j => by
        refine linearIndependent_fin2.2 ⟨hder 0 _, fun a ha => ?_⟩
        have hs := d.sign_det _ (hp j) _ (hq j) ((hpa j).trans (hqa j).symm) (hlt j)
        obtain ⟨e0, e1⟩ := hdiv 0 (p j).1
        obtain ⟨f0, f1⟩ := hdiv 0 (q j).1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, if_true, if_false,
          Bool.false_eq_true] at ha
        have a0 := congrArg (fun x => x 0) ha
        have a1 := congrArg (fun x => x 1) ha
        simp [e0, e1, f0, f1] at a0 a1
        rw [planeDet, ← a0, ← a1] at hs
        ring_nf at hs
        exact lt_irrefl _ hs
      eq_line' := ⟨_, fun t ht => hline 0 t ht⟩ }
  have hinj : ∀ ε : Fin k → Bool, Function.Injective (F fun j => if ε j then 1 else -1) := by
    intro ε t t' h
    rcases (heq _ t t').1 h with h' | ⟨j, c, hu, -⟩
    · exact h'
    · by_cases hε : ε j = true <;> simp [hε] at hu
  let T : (Fin k → Bool) → LongKnot := fun ε =>
    ⟨F fun j => if ε j then 1 else -1, hFu _, hder _, hinj ε, _, fun t ht => hline _ t ht⟩
  have hres : S.IsResolution T :=
    ⟨F, ⟨hF, fun t => rfl, hder, ⟨_, hline⟩, heq, htri⟩, fun ε t => rfl⟩
  -- the corners are the resolutions
  let J : (Fin k → Bool) → Finset ℕ := fun ε =>
    (Finset.univ.filter fun j => (s j = 1) ≠ (ε j = true)).image fun j => (e j : ℕ)
  have hmemJ : ∀ ε j, (e j : ℕ) ∈ J ε ↔ (s j = 1) ≠ (ε j = true) := fun ε j => by
    simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, h⟩ => e.injective (Subtype.ext h) ▸ hi, fun h => ⟨j, h, rfl⟩⟩
  have hfindp : ∀ j, (d.word.find? fun x => x.name = (e j : ℕ)) = some (p j).2 := fun j => by
    obtain ⟨y, hy⟩ : ∃ y, d.pts.find? (fun z => z.2.name = (e j : ℕ)) = some y := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      exact ⟨p j, hp j, by simp [hpa j]⟩
    obtain ⟨hy', A', B', hAB, hA'⟩ := List.find?_eq_some_iff_append.1 hy
    have hyn : y.2.name = (e j : ℕ) := of_decide_eq_true hy'
    rcases hnames j y (hAB ▸ by simp) hyn with rfl | rfl
    · simp only [word, List.find?_map, Function.comp_def]
      convert congrArg (Option.map Prod.snd) hy using 3
      · exact decide_eq_decide.2 Iff.rfl
      · rfl
    · have hpA : p j ∈ A' := by
        have hpm := hp j
        rw [hAB, List.mem_append, List.mem_cons] at hpm
        rcases hpm with h | h | h
        · exact h
        · exact absurd (congrArg Prod.fst h) (hlt j).ne
        · have hs := d.sorted
          rw [hAB, List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons] at hs
          exact absurd (hs.2.1.1 _ (List.mem_map_of_mem h)) (not_lt.2 (hlt j).le)
      simpa [hpa j] using hA' _ hpA
  have hTlift : ∀ ε, d.IsLift (resolveOver d (J ε)) (T ε) := by
    refine fun ε => ⟨hproj _, fun r hr r' hr' h hlt' => ?_⟩
    have e3 : ∀ t, T ε t 2 = z (fun j => if ε j then 1 else -1) t := fun t => by simp [T, F]
    rw [e3, e3]
    by_cases hj : ∃ j, r = p j
    · obtain ⟨j, rfl⟩ := hj
      obtain rfl : r' = q j := by
        rcases hnames j r' hr' (h ▸ hpa j) with h' | h'
        · exact absurd (congrArg Prod.fst h') hlt'.ne'
        · exact h'
      rw [hzp, hzq, hpa j]
      simp only [resolveOver, stdOver, hfindp, Option.map_some, hchord j, hmemJ]
      rcases Int.units_eq_one_or (s j) with h' | h' <;> cases hε : ε j <;> simp [h']
    · push Not at hj
      have hnot : r.2.name ∉ J ε := by
        simp only [J, Finset.mem_image, not_exists, not_and]
        intro j _ h'
        rcases hnames j r hr h'.symm with h'' | h''
        · exact hj j h''
        · subst h''
          rcases hnames j r' hr' (h.symm.trans (hqa j)) with h₃ | h₃
          · exact absurd hlt' (by rw [h₃]; exact not_lt.2 (hlt j).le)
          · exact absurd (congrArg Prod.fst h₃) hlt'.ne'
      simpa [resolveOver, hnot] using hother r hr r' hr' h hlt' hj _
  -- the sum
  have hsum := hv.2 k S T hn hres
  rw [value, Finset.smul_sum, ← hsum]
  refine (Finset.sum_nbij' (i := J) (j := fun K j => decide ((s j = 1) ≠ ((e j : ℕ) ∈ K)))
    (fun ε _ => ?_) (fun _ _ => Finset.mem_univ _) (fun ε _ => ?_) (fun K hK => ?_)
    (fun ε _ => ?_)).symm
  · rw [Finset.mem_powerset]
    intro a ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
    exact (e j).2
  · funext j
    by_cases h : s j = 1 <;> cases hε : ε j <;> simp [hmemJ, h, hε]
  · ext a
    by_cases ha : a ∈ chd d.word
    · obtain ⟨j, hj⟩ := e.surjective ⟨a, ha⟩
      obtain rfl : (e j : ℕ) = a := congrArg Subtype.val hj
      rw [hmemJ]
      by_cases h : s j = 1 <;> simp [h]
    · exact iff_of_false (fun h => ha (by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h; exact (e j).2))
        fun h => ha (Finset.mem_powerset.1 hK h)
  · rw [hv.1 _ _ ((hTlift ε).isotopic (d.exists_isLift _).choose_spec), smul_smul]
    congr 1
    have hsign : chordSign d = ∏ j, (s j : ℤ) := by
      rw [chordSign, ← Finset.prod_coe_sort,
        ← e.prod_comp fun a => (((d.word.find? fun x => x.name = (a : ℕ)).map Pt.sign).getD 1 : ℤ)]
      exact Finset.prod_congr rfl fun j _ => by simp [hfindp, s]
    rw [hsign, Finset.card_image_of_injective _ fun i j h => e.injective (Subtype.ext h)]
    rw [← Finset.prod_const, ← Finset.prod_const, Finset.prod_filter, Finset.prod_filter,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases Int.units_eq_one_or (s j) with h | h <;> cases hε : ε j <;> simp [h]

/-- The drawing of a regular long knot diagram: its word is that of the Gauss diagram and it has
the value of the knot. -/
theorem exists_ofKnot {v : LongKnot → A} (hv : ∀ K K' : LongKnot, K.Isotopic K' → v K = v K')
    {K : LongKnot} {G : BasedGaussDiagram} (h : K.HasGaussDiagram G) :
    ∃ d : Drawing, d.word = wordOf G ∧ d.value v = v K := by
  classical
  obtain ⟨⟨himm, htr, hno⟩, θ, hθ, hpair, hsign, hall⟩ := h
  obtain ⟨R, hR⟩ := K.eq_line'
  let pts : List (ℝ × Pt) := List.ofFn fun i =>
    (θ i, ⟨(G.headOf i : ℕ), some (G.isHead i), G.sign i⟩)
  have hword : pts.map Prod.snd = wordOf G := by simp [pts, wordOf, Function.comp_def]
  have hsmooth : ContDiff ℝ ∞ K.proj := (vertProjL.contDiff).comp K.contDiff'
  have hmate : ∀ i j, i ≠ j → (G.headOf i = G.headOf j ↔ j = G.partner i) := by
    intro i j hij
    refine ⟨fun h => ?_, fun h => by rw [h, G.headOf_partner]⟩
    unfold BasedGaussDiagram.headOf at h
    split_ifs at h with h1 h2
    · exact absurd h hij
    · rw [h, G.partner_partner]
    · exact h.symm
    · exact absurd (by simpa [G.partner_partner] using congrArg G.partner h) hij
  have hne : ∀ i, G.partner i ≠ i := fun i e => by
    have := G.isHead_partner i
    rw [e] at this
    cases hh : G.isHead i <;> simp [hh] at this
  have hdet : ∀ a b : EuclideanSpace ℝ (Fin 2), planeDet b a = -planeDet a b := fun a b => by
    simp [planeDet]; ring
  have hpos : ∀ i, G.isHead i = true →
      0 < ((G.sign i : ℤ) : ℝ) *
        planeDet (deriv K.proj (θ (G.partner i))) (deriv K.proj (θ i)) := by
    intro i hi
    have hli := htr _ _ (hθ.injective.ne (hne i)) (hpair i).1.symm
    have hnz : planeDet (deriv K.proj (θ (G.partner i))) (deriv K.proj (θ i)) ≠ 0 := fun h0 => by
      refine Fintype.not_linearIndependent_iff.2 ?_ hli
      simp only [planeDet] at h0
      set a := deriv K.proj (θ (G.partner i))
      set b := deriv K.proj (θ i)
      have ha := himm (θ (G.partner i))
      by_cases ha0 : a 0 = 0
      · have ha1 : a 1 ≠ 0 := fun h1 => ha (by ext k; fin_cases k <;> simp [a, ha0, h1])
        have hb0 : b 0 = 0 := by
          rw [ha0, zero_mul, zero_sub, neg_eq_zero] at h0
          exact (mul_eq_zero.1 h0).resolve_left ha1
        refine ⟨![b 1, -a 1], ?_, 1, by simpa using ha1⟩
        rw [Fin.sum_univ_two]
        ext k; fin_cases k <;> simp [a, b, ha0, hb0]
        ring
      · refine ⟨![b 0, -a 0], ?_, 1, by simpa using ha0⟩
        rw [Fin.sum_univ_two]
        ext k; fin_cases k <;> simp [a, b] <;> linarith
    rcases Int.units_eq_one_or (G.sign i) with h | h
    · simpa [h] using (hsign i hi).1 h
    · have := mt (hsign i hi).2 (by rw [h]; decide)
      simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        Left.neg_pos_iff]
      exact lt_of_le_of_ne (not_lt.1 this) hnz
  have hsorted : (pts.map Prod.fst).Pairwise (· < ·) := by
    simp only [pts, List.map_ofFn, List.pairwise_ofFn]
    exact fun i j hij => hθ hij
  let d : Drawing :=
    { curve := K.proj
      pts := pts
      contDiff := hsmooth
      deriv_ne_zero := himm
      eq_line := ⟨R, fun t ht => by
        ext k; fin_cases k <;> simp [LongKnot.proj, hR t ht, LongKnot.line, vertProj]⟩
      sorted := hsorted
      isValid := hword ▸ isValid_wordOf G
      meet := fun s t hst => by
        constructor
        · intro h
          obtain ⟨i, rfl⟩ := hall s t hst h
          obtain ⟨j, rfl⟩ := hall t _ hst.symm h.symm
          have hj : j = G.partner i := by
            rcases hno _ _ _ (h.symm) (hpair i).1 with e | e | e
            · exact absurd e hst.symm
            · exact absurd (hθ.injective e) (hne i).symm
            · exact hθ.injective e
          refine ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, _, List.mem_ofFn.2 ⟨j, rfl⟩, rfl, rfl, ?_⟩
          simp [hj, G.headOf_partner]
        · rintro ⟨_, hp, _, hq, rfl, rfl, h⟩
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hq
          have hij : i ≠ j := fun e => hst (by rw [e])
          rw [(hmate i j hij).1 (Fin.val_injective h)]
          exact (hpair i).1
      sign_det := fun p hp q hq h hlt => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hq
        have hij : i ≠ j := fun e => hlt.ne (by rw [e])
        obtain rfl := (hmate i j hij).1 (Fin.val_injective h)
        cases hi : G.isHead i
        · have := hpos (G.partner i) (by rw [G.isHead_partner, hi]; rfl)
          simpa [firstSign, hi, G.partner_partner, G.sign_partner] using this
        · have := hpos i hi
          rw [hdet] at this
          simpa [firstSign, hi] using this }
  refine ⟨d, hword, ?_⟩
  have hchd : chd d.word = ∅ := by
    change chd (pts.map Prod.snd) = ∅
    rw [hword, chd_wordOf]
  have hlift : ∀ J ⊆ chd d.word, d.IsLift (resolveOver d J) K := by
    intro J hJ
    rw [hchd, Finset.subset_empty] at hJ
    subst hJ
    refine ⟨fun t => rfl, fun p hp q hq h hlt => ?_⟩
    have hstd := stdOver_eq hp hq h hlt
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hq
    have hij : i ≠ j := fun e => hlt.ne (by rw [e])
    obtain rfl := (hmate i j hij).1 (Fin.val_injective h)
    have hh := (hpair (G.partner i)).2
    rw [G.partner_partner, G.isHead_partner] at hh
    cases hi : G.isHead i
    · simpa [resolveOver, hstd, hi] using hh.1 (by simp [hi])
    · simpa [resolveOver, hstd, hi] using (hpair i).2.1 hi
  rw [value_eq_of_isLift hv (fun _ => K) hlift]
  simp [chordSign, hchd]

end Drawing

end GaussWord
