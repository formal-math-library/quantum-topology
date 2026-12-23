/-
Changes inside a connected part of a planar wiring diagram.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TurnedHoles
import Canon.Lemmas.FurtherTheory.ColouredLink.PinnedComposite
import Canon.Lemmas.FurtherNotions.CutCable.Series
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Changes inside a part of a diagram

A part of a planar diagram consists of some of its holes and of arcs between them.  When these arcs
connect the holes, the diagram outside the part is planar, with one hole in the place of the part.
So the complexes in the holes of the part may be exchanged for others with which the part has an
equivalent complex.

## Main definitions and results

* `FurtherNotions.CutCable.IsLinked`: the holes of a diagram are connected by arcs.
* `FurtherNotions.CutCable.exists_flow`: flows on such a diagram with given values at the boundary.
* `FurtherNotions.CutCable.exists_outerDiagram`: the diagram outside a part.
* `FurtherNotions.CutCable.nonempty_homotopyEquiv_of_part`: changes inside a part.
-/

namespace FurtherNotions.CutCable

open BarNatan BarNatan.ArcDiagram CategoryTheory FurtherTheory.ColouredLink

section Flow

variable {κ : Type} {ls : κ → ℕ} {K : ℕ}

/-- The holes are connected by arcs between them: a function on the holes that takes equal values at
the two ends of each of these arcs is constant. -/
def IsLinked (B : ArcDiagram κ ls K) : Prop :=
  ∀ F : κ → ℚ, (∀ y y', B.pair (Sum.inr y) = Sum.inr y' → F y.1 = F y'.1) → ∀ i j, F i = F j

/-- The sums of a function over the holes. -/
def holeSum (κ : Type) (ls : κ → ℕ) (K : ℕ) : (ArcEnd κ ls K → ℚ) →ₗ[ℚ] κ → ℚ where
  toFun w j := ∑ q, w (Sum.inr ⟨j, q⟩)
  map_add' _ _ := funext fun _ => Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ => (Finset.mul_sum ..).symm

/-- **Flows with given values on the boundary** exist when the holes are connected. -/
theorem exists_flow [Finite κ] {B : ArcDiagram κ ls K} (hB : IsLinked B)
    {pin : Fin K → Σ j, Fin (ls j)} (hpin : ∀ p, B.pair (Sum.inl p) = Sum.inr (pin p))
    (u : Fin K → ℚ) (hu : ∑ p, u p = 0) :
    ∃ w : ArcEnd κ ls K → ℚ, (∀ x, w (B.pair x) = -w x) ∧ (∀ p, w (Sum.inl p) = -u p) ∧
      ∀ j, ∑ q, w (Sum.inr ⟨j, q⟩) = 0 := by
  classical
  have := Fintype.ofFinite κ
  let w₀ : ArcEnd κ ls K → ℚ := Sum.elim (fun p => -u p)
    fun y => Sum.elim u (fun _ => 0) (B.pair (Sum.inr y))
  have hw₀ : ∀ x, w₀ (B.pair x) = -w₀ x := by
    rintro (p | y)
    · have h : B.pair (Sum.inr (pin p)) = Sum.inl p := by rw [← hpin, B.pair_pair]
      rw [hpin]
      simp [w₀, h]
    · rcases h : B.pair (Sum.inr y) with p | y'
      · simp [w₀, h]
      · have h' : B.pair (Sum.inr y') = Sum.inr y := by rw [← h, B.pair_pair]
        simp [w₀, h, h']
  let V : Submodule ℚ (ArcEnd κ ls K → ℚ) :=
    { carrier := {w | (∀ x, w (B.pair x) = -w x) ∧ ∀ p, w (Sum.inl p) = 0}
      add_mem' := fun {a b} ha hb => ⟨fun x => by
        rw [Pi.add_apply, ha.1, hb.1, Pi.add_apply, neg_add], fun p => by
        rw [Pi.add_apply, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨fun _ => neg_zero.symm, fun _ => rfl⟩
      smul_mem' := fun c {a} ha => ⟨fun x => by
        rw [Pi.smul_apply, ha.1, smul_neg, Pi.smul_apply], fun p => by
        rw [Pi.smul_apply, ha.2, smul_zero]⟩ }
  suffices h : holeSum κ ls K w₀ ∈ V.map (holeSum κ ls K) by
    obtain ⟨w, ⟨hw, hw'⟩, h⟩ := h
    refine ⟨w₀ - w, fun x => ?_, fun p => ?_, fun j => ?_⟩
    · rw [Pi.sub_apply, hw₀, hw, Pi.sub_apply]
      ring
    · rw [Pi.sub_apply, hw', sub_zero]
      rfl
    · have := congrFun h j
      change ∑ q, (w₀ _ - w _) = 0
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact this.symm
  by_contra hmem
  obtain ⟨f, hf, hV⟩ := Submodule.exists_le_ker_of_notMem hmem
  refine hf ?_
  let F : κ → ℚ := fun i => f fun j => if i = j then 1 else 0
  have hF : ∀ v, f v = ∑ i, v i * F i := fun v => f.pi_apply_eq_sum_univ v
  have hconst : ∀ i j, F i = F j := by
    refine hB F fun y y' h => ?_
    have h' : B.pair (Sum.inr y') = Sum.inr y := by rw [← h, B.pair_pair]
    let d : ArcEnd κ ls K → ℚ := fun x =>
      (if x = Sum.inr y then 1 else 0) - if x = Sum.inr y' then 1 else 0
    have hswap : ∀ x {a b}, B.pair a = b → (B.pair x = a ↔ x = b) := fun x a b hab => by
      rw [← hab]
      exact ⟨fun h => by rw [← h, B.pair_pair], fun h => by rw [h, B.pair_pair]⟩
    have hd : d ∈ V := ⟨fun x => by simp [d, hswap x h, hswap x h'], fun p => by simp [d]⟩
    have h0 : f (holeSum κ ls K d) = 0 := hV (Submodule.mem_map_of_mem hd)
    have hs : ∀ y : Σ j, Fin (ls j), ∀ j, (∑ q, if (Sum.inr ⟨j, q⟩ : ArcEnd κ ls K) = Sum.inr y then
        (1 : ℚ) else 0) = if y.1 = j then 1 else 0 := by
      rintro ⟨i, q⟩ j
      by_cases hij : i = j
      · subst hij
        simp
      · rw [if_neg hij]
        refine Finset.sum_eq_zero fun p _ => if_neg fun e => hij ?_
        exact (congrArg Sigma.fst (Sum.inr_injective e)).symm
    have hd' : holeSum κ ls K d = (fun j => if y.1 = j then 1 else 0) -
        fun j => if y'.1 = j then 1 else 0 := by
      funext j
      change ∑ q : Fin (ls j), (_ - _) = _
      rw [Finset.sum_sub_distrib, hs, hs]
      rfl
    rw [hd', map_sub, sub_eq_zero] at h0
    exact h0
  have htot : ∑ i, holeSum κ ls K w₀ i = 0 := by
    have h1 : ∑ x, w₀ x = 0 := by
      have : ∑ x, w₀ x = -∑ x, w₀ x := by
        rw [← Finset.sum_neg_distrib]
        refine (Equiv.sum_comp B.pairPerm w₀).symm.trans (Finset.sum_congr rfl fun x _ => hw₀ x)
      linarith
    rw [Fintype.sum_sum_type, Fintype.sum_sigma] at h1
    have h2 : ∑ p, w₀ (Sum.inl p) = 0 := by
      change ∑ p, -u p = 0
      rw [Finset.sum_neg_distrib, hu, neg_zero]
    rw [h2, zero_add] at h1
    exact h1
  rw [hF]
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i₀⟩⟩
  · exact Finset.sum_eq_zero fun i _ => hκ.elim i
  · rw [Finset.sum_congr rfl fun i _ => by rw [hconst i i₀], ← Finset.sum_mul, htot, zero_mul]

end Flow

section Outer

variable {k : ℕ} {ι ι' κ : Type} {ks : ι → ℕ} {ks' : ι' → ℕ} {ls : κ → ℕ} {i₀ : ι}
  (σ : {i // i ≠ i₀} ⊕ κ ≃ ι')
  (h : ∀ x, Sum.elim (fun i : {i // i ≠ i₀} => ks i.1) ls x = ks' (σ x))

/-- A marked point of the refined diagram is one of the outer diagram or inside the part. -/
theorem refinedEnd_cases [DecidableEq ι] {B : ArcDiagram κ ls (ks i₀)}
    {pin : Fin (ks i₀) → Σ j, Fin (ls j)} (hpin : ∀ p, B.pair (Sum.inl p) = Sum.inr (pin p))
    (x : ArcEnd ι' ks' k) : (∃ u, refinedEnd σ h pin u = x) ∨
      ∃ y y', newEnd σ h y = x ∧ B.pair (Sum.inr y) = Sum.inr y' := by
  rcases x with q | ⟨c, p⟩
  · exact Or.inl ⟨Sum.inl q, rfl⟩
  · obtain ⟨i | j, rfl⟩ := σ.surjective c
    · exact Or.inl ⟨Sum.inr ⟨i.1, Fin.cast (h (Sum.inl i)).symm p⟩,
        refinedEnd_of_ne σ h pin i.2 _⟩
    · let y : Σ j, Fin (ls j) := ⟨j, Fin.cast (h (Sum.inr j)).symm p⟩
      rcases hy : B.pair (Sum.inr y) with r | y'
      · refine Or.inl ⟨Sum.inr ⟨i₀, r⟩, ?_⟩
        have hr : pin r = y := Sum.inr_injective ((hpin r).symm.trans (by rw [← hy, B.pair_pair]))
        rw [refinedEnd_self, hr]
        rfl
      · exact Or.inr ⟨y, y', rfl, hy⟩

/-- Different points inside the part stay different. -/
theorem newEnd_injective : Function.Injective (newEnd (k := k) σ h) := by
  rintro ⟨j, p⟩ ⟨j', p'⟩ e
  obtain ⟨hj, hp⟩ := Sigma.mk.inj (Sum.inr_injective e)
  obtain rfl : j = j' := Sum.inr_injective (σ.injective hj)
  obtain rfl : p = p' := Fin.cast_injective _ (eq_of_heq hp)
  rfl

/-- Different points of the outer diagram stay different. -/
theorem refinedEnd_injective [DecidableEq ι] {B : ArcDiagram κ ls (ks i₀)}
    {pin : Fin (ks i₀) → Σ j, Fin (ls j)} (hpin : ∀ p, B.pair (Sum.inl p) = Sum.inr (pin p)) :
    Function.Injective (refinedEnd (k := k) σ h pin) := by
  have hinj : Function.Injective pin := fun p p' e => Sum.inl_injective (B.pairPerm.injective
    ((hpin p).trans ((congrArg Sum.inr e).trans (hpin p').symm)))
  rintro (q | ⟨i, p⟩) (q' | ⟨i', p'⟩) e
  · exact congrArg Sum.inl (Sum.inl_injective e)
  · by_cases hi : i' = i₀
    · subst hi
      rw [refinedEnd_self] at e
      exact absurd e Sum.inl_ne_inr
    · rw [refinedEnd_of_ne σ h pin hi] at e
      exact absurd e Sum.inl_ne_inr
  · by_cases hi : i = i₀
    · subst hi
      rw [refinedEnd_self] at e
      exact absurd e Sum.inr_ne_inl
    · rw [refinedEnd_of_ne σ h pin hi] at e
      exact absurd e Sum.inr_ne_inl
  · by_cases hi : i = i₀ <;> by_cases hi' : i' = i₀
    · subst hi
      subst hi'
      rw [refinedEnd_self, refinedEnd_self] at e
      rw [hinj (newEnd_injective σ h e)]
    · subst hi
      rw [refinedEnd_self, refinedEnd_of_ne σ h pin hi'] at e
      exact absurd (σ.injective (Sigma.mk.inj (Sum.inr_injective e)).1) Sum.inr_ne_inl
    · subst hi'
      rw [refinedEnd_self, refinedEnd_of_ne σ h pin hi] at e
      exact absurd (σ.injective (Sigma.mk.inj (Sum.inr_injective e)).1) Sum.inl_ne_inr
    · rw [refinedEnd_of_ne σ h pin hi, refinedEnd_of_ne σ h pin hi'] at e
      obtain ⟨hc, hp⟩ := Sigma.mk.inj (Sum.inr_injective e)
      obtain rfl : i = i' := congrArg Subtype.val (Sum.inl_injective (σ.injective hc))
      obtain rfl : p = p' := Fin.cast_injective _ (eq_of_heq hp)
      rfl

/-- Turning a circle with its number of points named anew. -/
theorem finRotate_cast {a b : ℕ} (hab : a = b) (p : Fin a) :
    finRotate b (Fin.cast hab p) = Fin.cast hab (finRotate a p) := by
  subst hab
  rfl

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ] [DecidableEq κ]

/-- **The diagram outside a part** of a planar diagram is planar, with one hole in the place of the
part. -/
theorem exists_outerDiagram {B : ArcDiagram κ ls (ks i₀)} (hB : B.IsDrawable) (hl : IsLinked B)
    {pin : Fin (ks i₀) → Σ j, Fin (ls j)} (hpin : ∀ p, B.pair (Sum.inl p) = Sum.inr (pin p))
    {T : ArcDiagram ι' ks' k} (hT : T.IsDrawable)
    (hinner : ∀ y y', B.pair (Sum.inr y) = Sum.inr y' → T.pair (newEnd σ h y) = newEnd σ h y') :
    ∃ D : ArcDiagram ι ks k, D.IsDrawable ∧
      (∀ x, T.pair (refinedEnd σ h pin x) = refinedEnd σ h pin (D.pair x)) ∧
        D.loops = T.loops := by
  have inj := refinedEnd_injective (k := k) σ h hpin
  have hback : ∀ p, B.pair (Sum.inr (pin p)) = Sum.inl p := fun p => by rw [← hpin, B.pair_pair]
  -- the points of the outer diagram are not inside the part
  have hne : ∀ u y y', B.pair (Sum.inr y) = Sum.inr y' →
      refinedEnd (k := k) σ h pin u ≠ newEnd σ h y := by
    rintro (q | ⟨i, p⟩) y y' hy e
    · exact Sum.inl_ne_inr e
    · by_cases hi : i = i₀
      · subst hi
        rw [refinedEnd_self] at e
        rw [← newEnd_injective σ h e, hback] at hy
        exact Sum.inl_ne_inr hy
      · rw [refinedEnd_of_ne σ h pin hi] at e
        exact absurd (σ.injective (Sigma.mk.inj (Sum.inr_injective e)).1) Sum.inl_ne_inr
  have hmem : ∀ u, ∃ v, refinedEnd σ h pin v = T.pair (refinedEnd σ h pin u) := fun u => by
    rcases refinedEnd_cases σ h hpin (T.pair (refinedEnd σ h pin u)) with hv | ⟨y, y', hy, hy'⟩
    · exact hv
    · refine absurd ?_ (hne u y' y (by rw [← hy', B.pair_pair]))
      rw [← hinner y y' hy', hy, T.pair_pair]
  choose f hf using hmem
  let D : ArcDiagram ι ks k :=
    { pair := f
      pair_pair := fun x => inj (by rw [hf, hf, T.pair_pair])
      pair_ne := fun x e => T.pair_ne (refinedEnd σ h pin x) (by rw [← hf, e])
      loops := T.loops }
  refine ⟨D, isDrawable_of_forall_exists_potential fun z hz hout hin => ?_,
    fun x => (hf x).symm, rfl⟩
  -- the flow inside the part
  obtain ⟨w, hw, hwout, hwin⟩ := exists_flow hl hpin (fun p => (z (Sum.inr ⟨i₀, p⟩) : ℚ))
    (by exact_mod_cast hin i₀)
  have hwpin : ∀ p, w (Sum.inr (pin p)) = z (Sum.inr ⟨i₀, p⟩) := fun p => by
    rw [← hpin, hw, hwout, neg_neg]
  -- the flow on the whole diagram
  let zT : ArcEnd ι' ks' k → ℚ := Function.extend (refinedEnd σ h pin) (fun u => (z u : ℚ))
    (Function.extend (newEnd σ h) (fun y => w (Sum.inr y)) 0)
  have zT_out : ∀ u, zT (refinedEnd σ h pin u) = z u := fun u => inj.extend_apply _ _ u
  have zT_in : ∀ y, zT (newEnd σ h y) = w (Sum.inr y) := fun y => by
    rcases hy : B.pair (Sum.inr y) with p | y'
    · obtain rfl : pin p = y := Sum.inr_injective ((hpin p).symm.trans (by rw [← hy, B.pair_pair]))
      rw [hwpin, ← refinedEnd_self, zT_out]
    · refine (Function.extend_apply' _ _ _ ?_).trans ((newEnd_injective σ h).extend_apply _ _ y)
      rintro ⟨u, hu⟩
      exact hne u y y' hy hu
  have hzT : ∀ x, zT (T.pair x) = -zT x := fun x => by
    rcases refinedEnd_cases σ h hpin x with ⟨u, rfl⟩ | ⟨y, y', rfl, hy⟩
    · rw [← hf, zT_out, zT_out]
      exact_mod_cast hz u
    · rw [hinner y y' hy, zT_in, zT_in, ← hy, hw]
  obtain ⟨g, hg, hgz⟩ := hT.exists_potential zT hzT (by
    exact_mod_cast (Finset.sum_congr rfl fun q _ => zT_out (Sum.inl q)).trans
      (by exact_mod_cast hout)) fun c => by
    obtain ⟨i | j, rfl⟩ := σ.surjective c
    · refine (Equiv.sum_comp (finCongr (h (Sum.inl i))) _).symm.trans ?_
      refine (Finset.sum_congr rfl fun p _ => ?_).trans
        (by exact_mod_cast hin i.1 : ∑ p, (z (Sum.inr ⟨i.1, p⟩) : ℚ) = 0)
      exact (congrArg zT (refinedEnd_of_ne σ h pin i.2 p).symm).trans (zT_out _)
    · refine (Equiv.sum_comp (finCongr (h (Sum.inr j))) _).symm.trans ?_
      exact (Finset.sum_congr rfl fun p _ => zT_in ⟨j, p⟩).trans (hwin j)
  obtain ⟨b, hb, hbw⟩ := hB.exists_potential w hw (by
    rw [Finset.sum_congr rfl fun p _ => hwout p, Finset.sum_neg_distrib, neg_eq_zero]
    exact_mod_cast hin i₀) hwin
  have grot : ∀ x, g (rotPerm _ _ _ x) = g x - zT x := fun x => by
    have h1 := hg (T.pair x)
    rw [T.pair_pair] at h1
    rw [h1, hgz x]
    ring
  have brot : ∀ x, b (rotPerm _ _ _ x) = b x - w x := fun x => by
    have h1 := hb (B.pair x)
    rw [B.pair_pair] at h1
    rw [h1, hbw x]
    ring
  -- the two potentials differ by a constant on the holes of the part
  have hdiff : ∃ c, ∀ y, g (newEnd σ h y) = b (Sum.inr y) + c := by
    let d : (Σ j, Fin (ls j)) → ℚ := fun y => g (newEnd σ h y) - b (Sum.inr y)
    have drot : ∀ j (q : Fin (ls j)), d ⟨j, finRotate _ q⟩ = d ⟨j, q⟩ := fun j q => by
      have h1 := grot (newEnd σ h ⟨j, q⟩)
      have h2 := brot (Sum.inr ⟨j, q⟩)
      have h3 : rotPerm _ _ k (newEnd σ h ⟨j, q⟩) = newEnd σ h ⟨j, finRotate _ q⟩ :=
        congrArg Sum.inr (congrArg (Sigma.mk _) (finRotate_cast _ q))
      rw [h3, zT_in] at h1
      change g _ - b (rotPerm _ _ _ (Sum.inr ⟨j, q⟩)) = g _ - b _
      rw [h1, h2]
      ring
    let F : κ → ℚ := fun j => if hj : 0 < ls j then d ⟨j, ⟨0, hj⟩⟩ else 0
    have hF : ∀ y, d y = F y.1 := by
      rintro ⟨j, ⟨n, hn⟩⟩
      have hj : 0 < ls j := Nat.zero_lt_of_lt hn
      change _ = F j
      rw [show F j = d ⟨j, ⟨0, hj⟩⟩ from dif_pos hj]
      induction n with
      | zero => rfl
      | succ n ih =>
        refine (congrArg (fun q => d ⟨j, q⟩) (Fin.ext ?_)).trans
          ((drot j ⟨n, by omega⟩).trans (ih (by omega)))
        rw [val_finRotate, if_neg (by simp only; omega)]
    have hconst := hl F fun y y' hy => by
      rw [← hF, ← hF]
      have h1 := hgz (newEnd σ h y)
      have h2 := hbw (Sum.inr y)
      rw [hinner y y' hy, zT_in] at h1
      rw [hy] at h2
      change g _ - b _ = g _ - b _
      linarith
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j₀⟩⟩
    · exact ⟨0, fun y => hκ.elim y.1⟩
    · refine ⟨F j₀, fun y => ?_⟩
      rw [← hconst y.1 j₀, ← hF]
      ring
  obtain ⟨c, hc⟩ := hdiff
  have hrot : ∀ y, g (refinedEnd σ h pin (rotPerm _ _ _ y)) =
      g (refinedEnd σ h pin y) - z y := by
    rintro (q | ⟨i, p⟩)
    · exact (grot (Sum.inl q)).trans (congrArg (g (Sum.inl q) - ·) (zT_out (Sum.inl q)))
    · by_cases hi : i = i₀
      · subst hi
        change g (refinedEnd σ h pin (Sum.inr ⟨i, finRotate _ p⟩)) = _
        rw [refinedEnd_self, refinedEnd_self, hc, hc]
        have h1 : ∀ p, b (Sum.inr (pin p)) = b (rotPerm _ _ _ (Sum.inl p)) := fun p => by
          rw [brot, hbw (Sum.inl p), hpin]
          ring
        have h2 : rotPerm κ ls _ (Sum.inl (finRotate (ks i) p)) = Sum.inl p :=
          congrArg Sum.inl ((finRotate (ks i)).symm_apply_apply p)
        have h3 := hbw (Sum.inl p)
        rw [hpin, hwout] at h3
        rw [h1, h2]
        linarith
      · change g (refinedEnd σ h pin (Sum.inr ⟨i, finRotate _ p⟩)) = _
        rw [← zT_out, refinedEnd_of_ne σ h pin hi, refinedEnd_of_ne σ h pin hi, ← grot]
        exact congrArg g (congrArg Sum.inr (congrArg (Sigma.mk _) (finRotate_cast _ p).symm))
  refine ⟨fun x => g (refinedEnd σ h pin x), fun x => ?_, fun x => ?_⟩
  · change g (refinedEnd σ h pin (rotPerm _ _ _ (f x))) = _
    have h1 := hgz (refinedEnd σ h pin x)
    have h2 : z (f x) = -z x := hz x
    rw [zT_out] at h1
    rw [hrot, hf, h2]
    push_cast
    linarith
  · change (z x : ℚ) = g (refinedEnd σ h pin x) - g (refinedEnd σ h pin (f x))
    rw [hf, ← hgz, zT_out]

end Outer

section Change

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {k K : ℕ} {ι κ : Type} {ks : ι → ℕ}
  [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

/-- **Changes inside a part**: when the complexes in some holes of a planar diagram are changed and
the operation of a connected part that contains these holes stays the same, so does the operation of
the whole diagram. -/
theorem nonempty_homotopyEquiv_of_part (f : κ ↪ ι) {B : ArcDiagram κ (fun j => ks (f j)) K}
    (hB : B.IsDrawable) (hl : IsLinked B) (hloops : B.loops = 0)
    (hpin : ∀ p, ∃ y, B.pair (Sum.inl p) = Sum.inr y) {T : ArcDiagram ι ks k} (hT : T.IsDrawable)
    (hinner : ∀ y y', B.pair (Sum.inr y) = Sum.inr y' →
      T.pair (Sum.inr ⟨f y.1, y.2⟩) = Sum.inr ⟨f y'.1, y'.2⟩)
    (hc : StepsByOne sh) {Ω Ω' : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) sh}
    (hΩ : ∀ i, boundedAbove (Ω i)) (hΩ' : ∀ i, boundedAbove (Ω' i))
    (hout : ∀ i ∉ Set.range f, Nonempty (HomotopyEquiv (Ω i) (Ω' i)))
    (e : Nonempty (HomotopyEquiv
      (B.aboveComplexOp hB hc (fun j => Ω (f j)) fun j => hΩ (f j))
      (B.aboveComplexOp hB hc (fun j => Ω' (f j)) fun j => hΩ' (f j)))) :
    Nonempty (HomotopyEquiv (T.aboveComplexOp hT hc Ω hΩ) (T.aboveComplexOp hT hc Ω' hΩ')) := by
  classical
  let _ : LinearOrder (Option {i // i ∉ Set.range f}) :=
    inferInstanceAs (LinearOrder (WithBot {i // i ∉ Set.range f}))
  let kJ : Option {i // i ∉ Set.range f} → ℕ := fun
    | none => K
    | some i => ks i.1
  let σ : {o : Option {i // i ∉ Set.range f} // o ≠ none} ⊕ κ ≃ ι :=
    { toFun := fun
        | Sum.inl ⟨some i, _⟩ => i.1
        | Sum.inr j => f j
      invFun := fun i => if hi : i ∈ Set.range f then Sum.inr hi.choose
        else Sum.inl ⟨some ⟨i, hi⟩, Option.some_ne_none _⟩
      left_inv := by
        rintro (⟨_ | i, hi⟩ | j)
        · exact absurd rfl hi
        · exact dif_neg i.2
        · have hj : f j ∈ Set.range f := ⟨j, rfl⟩
          exact (dif_pos hj).trans (congrArg Sum.inr (f.injective hj.choose_spec))
      right_inv := fun i => by
        by_cases hi : i ∈ Set.range f
        · simp only [dif_pos hi]
          exact hi.choose_spec
        · simp only [dif_neg hi] }
  have h : ∀ x, Sum.elim (fun i : {o : Option {i // i ∉ Set.range f} // o ≠ none} => kJ i.1)
      (fun j => ks (f j)) x = ks (σ x) := by
    rintro (⟨_ | i, hi⟩ | j)
    · exact absurd rfl hi
    · rfl
    · rfl
  choose pin hpin using hpin
  obtain ⟨D, hD, hDT, hDl⟩ := exists_outerDiagram (i₀ := none) (ks := kJ) σ h hB hl hpin hT
    hinner
  have key : ∀ (Ω : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) sh)
      (hΩ : ∀ i, boundedAbove (Ω i)),
      ∃ (Φ : ∀ o, HomologicalComplex (Mat_ (ShiftedDotted R (kJ o))) sh)
        (hΦ : ∀ o, boundedAbove (Φ o)),
        Φ none = B.aboveComplexOp hB hc (fun j => Ω (f j)) (fun j => hΩ (f j)) ∧
          (∀ i : {i // i ∉ Set.range f}, Φ (some i) = Ω i.1) ∧ Nonempty (HomotopyEquiv
            (T.aboveComplexOp hT hc Ω hΩ) (D.aboveComplexOp hD hc Φ hΦ)) := by
    intro Ω hΩ
    let Φ : ∀ o, HomologicalComplex (Mat_ (ShiftedDotted R (kJ o))) sh := fun
      | none => B.aboveComplexOp hB hc (fun j => Ω (f j)) fun j => hΩ (f j)
      | some i => Ω i.1
    have hΦ : ∀ o, boundedAbove (Φ o) := fun
      | none => boundedAbove_aboveComplexOp B hB hc _
      | some i => hΩ i.1
    refine ⟨Φ, hΦ, rfl, fun _ => rfl, ?_⟩
    exact nonempty_homotopyEquiv_refine (i₀ := none) σ h D hD B hB pin hpin T hT hDT hinner
      (by rw [hDl, hloops, add_zero]) hc Φ hΦ (fun j => Ω (f j)) (fun j => hΩ (f j)) Ω hΩ
      (by
        rintro ⟨_ | i, hi⟩
        · exact absurd rfl hi
        · exact HEq.rfl)
      (fun j => HEq.rfl) ⟨HomotopyEquiv.refl _⟩
  obtain ⟨Φ, hΦ, h₀, h₁, ⟨a⟩⟩ := key Ω hΩ
  obtain ⟨Φ', hΦ', h₀', h₁', ⟨a'⟩⟩ := key Ω' hΩ'
  obtain ⟨b⟩ := nonempty_homotopyEquiv_aboveComplexOp D hD hc hΦ hΦ' fun
    | none => by
      rw [h₀, h₀']
      exact e
    | some i => by
      rw [h₁, h₁']
      exact hout i.1 i.2
  exact ⟨a.trans (b.trans a'.symm)⟩

end Change

section Turned

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {k K : ℕ} {ι κ : Type} {ks : ι → ℕ}
  {ls : κ → ℕ} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

/-- **Changes inside a part** whose holes are numbered differently: along `σ` the points of its
holes are those of the diagram. -/
theorem nonempty_homotopyEquiv_of_turnedPart (f : κ ↪ ι) (σ : ∀ j, Fin (ls j) ≃ Fin (ks (f j)))
    (hσ : ∀ j q, σ j (finRotate _ q) = finRotate _ (σ j q)) {B : ArcDiagram κ ls K}
    (hB : B.IsDrawable) (hl : IsLinked B) (hloops : B.loops = 0)
    (hpin : ∀ p, ∃ y, B.pair (Sum.inl p) = Sum.inr y) {T : ArcDiagram ι ks k} (hT : T.IsDrawable)
    (hinner : ∀ y y', B.pair (Sum.inr y) = Sum.inr y' →
      T.pair (Sum.inr ⟨f y.1, σ y.1 y.2⟩) = Sum.inr ⟨f y'.1, σ y'.1 y'.2⟩)
    (hc : StepsByOne sh) {Ω Ω' : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) sh}
    (hΩ : ∀ i, boundedAbove (Ω i)) (hΩ' : ∀ i, boundedAbove (Ω' i))
    (hout : ∀ i ∉ Set.range f, Nonempty (HomotopyEquiv (Ω i) (Ω' i)))
    {Θ Θ' : ∀ j, HomologicalComplex (Mat_ (ShiftedDotted R (ls j))) sh}
    (hΘ : ∀ j, boundedAbove (Θ j)) (hΘ' : ∀ j, boundedAbove (Θ' j))
    (t : ∀ j, Nonempty (HomotopyEquiv ((turnedRadial (σ j)).aboveComplexOp
      (isDrawable_turnedRadial _ (hσ j)) hc (fun _ => Ω (f j)) fun _ => hΩ (f j)) (Θ j)))
    (t' : ∀ j, Nonempty (HomotopyEquiv ((turnedRadial (σ j)).aboveComplexOp
      (isDrawable_turnedRadial _ (hσ j)) hc (fun _ => Ω' (f j)) fun _ => hΩ' (f j)) (Θ' j)))
    (e : Nonempty (HomotopyEquiv (B.aboveComplexOp hB hc Θ hΘ) (B.aboveComplexOp hB hc Θ' hΘ'))) :
    Nonempty (HomotopyEquiv (T.aboveComplexOp hT hc Ω hΩ) (T.aboveComplexOp hT hc Ω' hΩ')) := by
  let φ : ArcEnd κ ls K ≃ ArcEnd κ (fun j => ks (f j)) K :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight σ)
  let B' : ArcDiagram κ (fun j => ks (f j)) K :=
    { pair := fun x => φ (B.pair (φ.symm x))
      pair_pair := fun x => by
        rw [Equiv.symm_apply_apply, B.pair_pair, Equiv.apply_symm_apply]
      pair_ne := fun x h => B.pair_ne (φ.symm x) ((Equiv.symm_apply_eq φ).2 h.symm).symm
      loops := B.loops }
  have hφ : ∀ x, B'.pair (φ x) = φ (B.pair x) := fun x => by
    change φ (B.pair (φ.symm (φ x))) = _
    rw [Equiv.symm_apply_apply]
  have hB' : B'.IsDrawable := by
    refine (isDrawable_congr φ ?_ fun x => (hφ x).symm).1 hB
    rintro (q | ⟨j, q⟩)
    · rfl
    · exact congrArg Sum.inr (congrArg (Sigma.mk j) (hσ j q))
  have key : ∀ (Ω : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) sh)
      (hΩ : ∀ i, boundedAbove (Ω i))
      (Θ : ∀ j, HomologicalComplex (Mat_ (ShiftedDotted R (ls j))) sh)
      (hΘ : ∀ j, boundedAbove (Θ j)) (_ : ∀ j, Nonempty (HomotopyEquiv
        ((turnedRadial (σ j)).aboveComplexOp (isDrawable_turnedRadial _ (hσ j)) hc
          (fun _ => Ω (f j)) fun _ => hΩ (f j)) (Θ j))),
      Nonempty (HomotopyEquiv (B'.aboveComplexOp hB' hc (fun j => Ω (f j)) fun j => hΩ (f j))
        (B.aboveComplexOp hB hc Θ hΘ)) := fun Ω hΩ Θ hΘ t => by
    obtain ⟨a⟩ := nonempty_boundedAboveOperation_turnHoles (R := R) (Equiv.refl κ) σ
      (fun j => isDrawable_turnedRadial _ (hσ j)) B hB B' hB' (fun x => by
        have h : ∀ x, Sum.map id (Sigma.map (Equiv.refl κ) fun i => σ i) x = φ x := by
          rintro (q | ⟨j, q⟩) <;> rfl
        exact (congrArg B'.pair (h x)).trans ((hφ x).trans (h _).symm)) rfl hc
      (fun j => Ω (f j)) fun j => hΩ (f j)
    obtain ⟨b⟩ := nonempty_homotopyEquiv_aboveComplexOp B hB hc
      (fun j => boundedAbove_aboveComplexOp _ (isDrawable_turnedRadial _ (hσ j)) hc
        fun _ => hΩ (f j)) hΘ t
    exact ⟨(HomotopyEquiv.ofIso a).trans b⟩
  obtain ⟨a⟩ := key Ω hΩ Θ hΘ t
  obtain ⟨a'⟩ := key Ω' hΩ' Θ' hΘ' t'
  obtain ⟨e⟩ := e
  refine nonempty_homotopyEquiv_of_part f hB' (fun F hF => hl F fun y y' h => ?_) hloops
    (fun p => ?_) hT (fun y y' h => ?_) hc hΩ hΩ' hout ⟨a.trans (e.trans a'.symm)⟩
  · exact hF ⟨y.1, σ y.1 y.2⟩ ⟨y'.1, σ y'.1 y'.2⟩ ((hφ (Sum.inr y)).trans (congrArg φ h))
  · obtain ⟨y, hy⟩ := hpin p
    exact ⟨⟨y.1, σ y.1 y.2⟩, (hφ (Sum.inl p)).trans (congrArg φ hy)⟩
  · obtain ⟨z, hz⟩ := φ.surjective (Sum.inr y)
    obtain ⟨z', hz'⟩ := φ.surjective (Sum.inr y')
    rw [← hz, ← hz', hφ] at h
    have h' := φ.injective h
    rcases z with q | z
    · exact absurd hz Sum.inl_ne_inr
    rcases z' with q | z'
    · exact absurd hz' Sum.inl_ne_inr
    obtain rfl := Sum.inr_injective hz
    obtain rfl := Sum.inr_injective hz'
    exact hinner z z' h'

end Turned

end FurtherNotions.CutCable
