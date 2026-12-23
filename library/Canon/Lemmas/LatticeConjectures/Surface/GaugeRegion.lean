/-
The faces on which every flat crossing labelling is a coboundary.
-/
import Canon.Lemmas.LatticeConjectures.LevinWen.Gauge
import Canon.Lemmas.LatticeConjectures.Surface.CornerPotential
import Canon.Lemmas.LatticeConjectures.Surface.Fill
import Canon.Lemmas.LatticeConjectures.Surface.Kills

/-!
# Gauge regions of sets of faces that lie in a disc

Let `K` be a killing set of edges that spans the surface and let every flat labelling have a
corner potential that is constant along the sides in `K`. The faces cut out by `K` form regions:
two faces are in one region when a chain of edges outside `K` joins them. A region is exceptional
when some potential is not constant around one of its faces. Two exceptional regions of one
component would make the indicator of the unit of a finite group the sum of two functions, each
invariant under a translation by an element different from the unit and compatible with all
right translations; there are too few such sums. So a component has at most one exceptional
region, and off it every flat labelling is a gauge transform of the trivial one.

## Main results

* `LatticeConjectures.Surface.not_exists_add_invariant`: the counting lemma.
* `LatticeConjectures.Surface.SameRegion`: the regions cut out by a set of edges.
* `LatticeConjectures.Surface.sameRegion_of_ne_one`,
  `LatticeConjectures.Surface.sameRegion_of_defects`: a component has one exceptional region.
* `LatticeConjectures.Surface.exists_isGaugeRegion`: a gauge region for a set of edges whose
  closed faces lie in a disc.
* `LatticeConjectures.Surface.exists_isGaugeRegion_of_meeting`: the same for the edges in a set
  of edges and vertices, the faces meeting it lying in a disc.
-/

namespace LatticeConjectures.Surface

open CombinatorialMapB

/-- A function invariant under left translation by `q` is determined by its values on one inverse
representative of each left coset of the cyclic group of `q`. -/
theorem eq_of_invariant_of_cosets {G β : Type*} [Group G] [Finite G] {q : G} {f f' : G → β}
    (hf : ∀ h, f (q * h) = f h) (hf' : ∀ h, f' (q * h) = f' h)
    (h : ∀ x : G ⧸ Subgroup.zpowers q, f x.out⁻¹ = f' x.out⁻¹) : f = f' := by
  funext g
  have hz : ∀ z ∈ Subgroup.zpowers q, ∀ g', f (z * g') = f g' ∧ f' (z * g') = f' g' := by
    intro z hz
    rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hz
    obtain ⟨n, rfl⟩ := hz
    induction n with
    | zero => intro g'; simp
    | succ n ih => intro g'; rw [pow_succ', mul_assoc, hf, hf']; exact ih g'
  obtain ⟨z, hzq⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers q) g⁻¹
  have hg : g = (z : G) * (QuotientGroup.mk (s := Subgroup.zpowers q) g⁻¹).out⁻¹ := by
    rw [hzq, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  rw [hg, (hz _ z.2 _).1, (hz _ z.2 _).2, h]

/-- In a finite group the indicator of one element is not the sum modulo two of a function
invariant under left translation by `q` and one invariant under left translation by `r`, when
both `q` and `r` differ from the unit. -/
theorem not_exists_add_invariant {G : Type*} [Group G] [Finite G] [DecidableEq G] {q r : G}
    (hq : q ≠ 1) (hr : r ≠ 1) {σ τ : G → ZMod 2} (hσ : ∀ h, σ (q * h) = σ h)
    (hτ : ∀ h, τ (r * h) = τ h) : ¬ ∀ h, σ h + τ h = if h = 1 then 1 else 0 := by
  intro hsum
  have := Fintype.ofFinite G
  let A (z : G) := {f : G → ZMod 2 // ∀ h, f (z * h) = f h}
  have hcard : ∀ z : G, z ≠ 1 → Nat.card (A z) * Nat.card (A z) ≤ Nat.card (G → ZMod 2) := by
    intro z hz
    let res : A z → (G ⧸ Subgroup.zpowers z → ZMod 2) := fun f x => f.1 x.out⁻¹
    have hres : Function.Injective res := fun f f' hff =>
      Subtype.ext (eq_of_invariant_of_cosets f.2 f'.2 (congrFun hff))
    have h1 := Nat.card_le_card_of_injective res hres
    have h2 : 1 < Nat.card (Subgroup.zpowers z) :=
      (Subgroup.zpowers z).one_lt_card_iff_ne_bot.2 (Subgroup.zpowers_ne_bot.2 hz)
    have h3 : Nat.card (G ⧸ Subgroup.zpowers z) + Nat.card (G ⧸ Subgroup.zpowers z) ≤
        Nat.card G := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers z), ← mul_two]
      exact Nat.mul_le_mul_left _ h2
    refine (Nat.mul_le_mul h1 h1).trans ?_
    simp only [Nat.card_fun, Nat.card_zmod, ← pow_add]
    exact Nat.pow_le_pow_right two_pos h3
  let Φ : A q × A r → (G → ZMod 2) := fun p => p.1.1 + p.2.1
  have hΦ : Function.Surjective Φ := fun f =>
    ⟨(⟨fun h => ∑ g, f g * σ (h * g⁻¹), fun h => by simp only [mul_assoc, hσ]⟩,
      ⟨fun h => ∑ g, f g * τ (h * g⁻¹), fun h => by simp only [mul_assoc, hτ]⟩), by
      funext h
      simp [Φ, ← Finset.sum_add_distrib, ← mul_add, hsum, mul_inv_eq_one]⟩
  have hle : Nat.card (A q × A r) ≤ Nat.card (G → ZMod 2) := by
    rw [Nat.card_prod]
    rcases le_total (Nat.card (A q)) (Nat.card (A r)) with h | h
    · exact (Nat.mul_le_mul_right _ h).trans (hcard r hr)
    · exact (Nat.mul_le_mul_left _ h).trans (hcard q hq)
  have hinj := (hΦ.bijective_of_nat_card_le hle).1
  have hne := hinj (a₁ := (⟨fun _ => 1, fun _ => rfl⟩, ⟨fun _ => 1, fun _ => rfl⟩))
    (a₂ := (⟨fun _ => 0, fun _ => rfl⟩, ⟨fun _ => 0, fun _ => rfl⟩))
    (by funext h; simp [Φ, CharTwo.add_self_eq_zero])
  exact one_ne_zero (α := ZMod 2) (congrFun (congrArg (fun p => p.1.1) hne) 1)

variable {D V E F : Type*} [Finite D] (Γ : CombinatorialMapB D V E F)

/-- Two faces are in one region of the surface cut along a set `K` of edges when edges outside
`K` lead from one to the other. -/
def SameRegion (K : Set D) : F → F → Prop :=
  Relation.EqvGen fun p q => ∃ d ∉ K, Γ.face d = p ∧ Γ.face (Γ.flip d) = q

variable {Γ}

/-- The dart before a dart at its vertex. -/
theorem vert_rot_symm_eq (d : D) : Γ.vert (Γ.rot.symm d) = Γ.vert d := by
  rw [← vert_rot_eq Γ (Γ.rot.symm d), Equiv.apply_symm_apply]

omit [Finite D] in
/-- Two elements with `x * a = b * x` are one together. -/
theorem eq_one_iff_of_mul_eq {G : Type*} [Group G] {a b x : G} (h : x * a = b * x) :
    a = 1 ↔ b = 1 :=
  ⟨fun h' => mul_eq_right.1 (by rw [← h, h', mul_one]),
    fun h' => mul_eq_left.1 (by rw [h, h', one_mul])⟩

/-- A function on the corners that is unchanged around the vertices and along the sides in `K`
takes one value at joined vertices. -/
theorem corner_eq_of_joined {β : Type*} {K : Set D} {f : D → β}
    (hrot : ∀ d, f (Γ.rot.symm d) = f d) (hside : ∀ d ∈ K, f (Γ.rot.symm (Γ.flip d)) = f d)
    {a b : D} (h : Joined Γ K (Γ.vert a) (Γ.vert b)) : f a = f b := by
  have hvert : ∀ x y, Γ.vert x = Γ.vert y → f x = f y := fun x y hxy =>
    apply_eq_of_sameCycle (fun d => by
      conv_rhs => rw [← Γ.rot.symm_apply_apply d, hrot]) ((Γ.vert_eq_iff x y).1 hxy)
  generalize hv : Γ.vert b = v at h
  induction h generalizing b with
  | refl => exact hvert a b hv.symm
  | tail _ hd ih =>
    obtain ⟨d, hdK, rfl, hd2⟩ := hd
    rw [ih rfl, ← hside d hdK]
    exact hvert _ _ (by rw [← vert_rot_eq Γ (Γ.rot.symm (Γ.flip d)), Equiv.apply_symm_apply,
      hd2, hv])

/-- A function on the corners that is unchanged along the faces and across the edges outside `K`
takes one value on each region. -/
theorem corner_eq_of_sameRegion {β : Type*} {K : Set D} {f : D → β}
    (hface : ∀ d, f (Γ.rot.symm (Γ.flip d)) = f d)
    (hacross : ∀ d ∉ K, f (Γ.rot.symm d) = f d) {a b : D}
    (h : SameRegion Γ K (Γ.face a) (Γ.face b)) : f a = f b := by
  have hc : ∀ x y, Γ.face x = Γ.face y → f x = f y := fun x y hxy =>
    apply_eq_of_sameCycle (fun d => hface d) ((Γ.face_eq_iff x y).1 hxy)
  let g : F → β := fun p => f (Function.surjInv Γ.face_surjective p)
  have hg : ∀ d, g (Γ.face d) = f d := fun d =>
    hc _ _ (Function.surjInv_eq Γ.face_surjective _)
  have key : ∀ p q, SameRegion Γ K p q → g p = g q := fun p q hpq => by
    induction hpq with
    | rel p q hd =>
      obtain ⟨d, hdK, rfl, rfl⟩ := hd
      rw [hg, hg, ← hacross d hdK]
      exact hc _ _ (face_flip_eq Γ d).symm
    | refl p => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  rw [← hg a, ← hg b]
  exact key _ _ h

variable {G : Type*} [Group G] [Finite G] {K : Set D}

/-- Two edges on which a flat connection that is trivial on a killing set is not trivial lie in one
region, if they lie in one component. -/
theorem sameRegion_of_ne_one (hKflip : ∀ d ∈ K, Γ.flip d ∈ K) (hK : Kills Γ K) {ψ : D → G}
    (hψ : Γ.IsFlat ψ) (hK1 : ∀ d ∈ K, ψ d = 1) {e e' : D} (he : ψ e ≠ 1) (he' : ψ e' ≠ 1)
    (hjoin : ∀ d, Joined Γ K (Γ.vert d) (Γ.vert (Γ.flip d)))
    (hee : Joined Γ K (Γ.vert e) (Γ.vert e')) :
    SameRegion Γ K (Γ.face e) (Γ.face e') := by
  classical
  by_contra hne
  have := Fintype.ofFinite D
  have := Fintype.ofFinite G
  let τ : D → Equiv.Perm G := fun d => MulAction.toPermHom G G (ψ d)
  have hτ : Γ.IsFlat τ := ⟨fun d => by simp only [τ, hψ.1 d, map_inv], fun d n hn => by
    have := congrArg (MulAction.toPermHom G G) (hψ.2 d n hn)
    rwa [map_list_prod, List.map_map, map_one] at this⟩
  have hτs : ∀ d x, (τ d).symm x = (ψ d)⁻¹ * x := fun d x => by
    rw [Equiv.symm_apply_eq]
    simp [τ, MulAction.toPerm_apply]
  let θ : D → ZMod 2 := fun d => if SameRegion Γ K (Γ.face e) (Γ.face d) then 1 else 0
  let a : D → ZMod 2 := fun d => θ d + θ (Γ.rot.symm d)
  have hθφ : ∀ d, θ (Γ.rot.symm (Γ.flip d)) = θ d := fun d => by
    simp only [θ, face_rot_symm_flip]
  have haflip : ∀ d, a (Γ.flip d) = a d := fun d => by
    simp only [a, θ, ← face_flip_eq Γ, Γ.flip_flip]
    exact add_comm _ _
  have haK : ∀ d ∉ K, a d = 0 := fun d hd => by
    have h : SameRegion Γ K (Γ.face d) (Γ.face (Γ.rot.symm d)) :=
      Relation.EqvGen.rel _ _ ⟨d, hd, rfl, face_flip_eq Γ d⟩
    have h' : θ (Γ.rot.symm d) = θ d := if_congr
      ⟨fun h1 => h1.trans _ _ _ h.symm, fun h1 => h1.trans _ _ _ h⟩ rfl rfl
    simp only [a, h', CharTwo.add_self_eq_zero]
  let C : D × G → ZMod 2 := fun x => if x.2 = 1 then a x.1 else 0
  obtain ⟨T, hTφ, hTe⟩ := exists_cover_fill hKflip hK hτ C (fun d x => by
      by_cases hd : d ∈ K
      · simp [C, hτs, hK1 d hd, haflip]
      · simp [C, haflip, haK d hd])
    (fun d x h => by
      by_contra hd
      simp [C, haK d hd] at h)
    fun v x => by
      by_cases hx : x = 1
      · simp only [C, hx, if_true, a, Finset.sum_add_distrib, Finset.sum_filter]
        rw [← Equiv.sum_comp Γ.rot (fun d => if Γ.vert d = v then θ (Γ.rot.symm d) else 0)]
        simp only [vert_rot_eq, Equiv.symm_apply_apply, CharTwo.add_self_eq_zero]
      · simp [C, hx]
  have hTrot : ∀ d x, T (Γ.rot.symm d, x) = T (d, x) + C (d, x) := fun d x => by
    have h := hTφ (Γ.flip d) ((τ d).symm x)
    simp only [hτs, hψ.1, inv_inv, mul_inv_cancel_left] at h
    rw [← hTe d x, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, hτs]
    simpa [Equiv.Perm.mul_apply, Γ.flip_flip] using h
  let υ : D → G → ZMod 2 := fun d x => T (d, x) + if x = 1 then θ d else 0
  have hυrot : ∀ d, υ (Γ.rot.symm d) = υ d := fun d => by
    funext x
    simp only [υ, hTrot, C, a]
    by_cases hx : x = 1
    · simp only [hx, if_true]
      rw [add_assoc, add_assoc (θ d), CharTwo.add_self_eq_zero, add_zero]
    · simp [hx]
  have hυside : ∀ d ∈ K, υ (Γ.rot.symm (Γ.flip d)) = υ d := fun d hd => by
    funext x
    have h := hTφ d x
    simp only [hτs, hK1 d hd, inv_one, one_mul] at h
    simp only [υ, hθφ]
    rw [← h]
    rfl
  have hcomp : ∀ d, υ (Γ.rot.symm (Γ.flip d)) = υ d := fun d =>
    (corner_eq_of_joined hυrot hυside (by
      rw [← vert_rot_eq Γ (Γ.rot.symm (Γ.flip d)), Equiv.apply_symm_apply]
      exact hjoin d)).symm
  have hinv : ∀ d x, υ d (ψ d * x) + (if ψ d * x = 1 then θ d else 0) =
      υ d x + if x = 1 then θ d else 0 := fun d x => by
    have h := hTφ d (ψ d * x)
    rw [hτs, inv_mul_cancel_left] at h
    conv_rhs => rw [← hcomp d, ← hθφ d]
    simp only [υ, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    exact h.symm
  have hθe : θ e = 1 := if_pos (Relation.EqvGen.refl _)
  have hθe' : θ e' = 0 := if_neg hne
  have hυ : υ e = υ e' := corner_eq_of_joined hυrot hυside hee
  refine not_exists_add_invariant he he' (σ := fun x => υ e x + if x = 1 then 1 else 0)
    (τ := υ e') (fun x => by simpa [hθe] using hinv e x)
    (fun x => by simpa [hθe'] using hinv e' x) fun x => ?_
  rw [hυ, add_right_comm, CharTwo.add_self_eq_zero, zero_add]

/-- Two corners at which potentials of flat labellings fail to be constant along their faces lie
in one region, if they lie in one component. -/
theorem sameRegion_of_defects (hKflip : ∀ d ∈ K, Γ.flip d ∈ K) (hK : Kills Γ K)
    {c L : D → G} (hc : IsCrossingFlat Γ c) (hLr : ∀ d, L d = c d * L (Γ.rot.symm d))
    (hLK : ∀ d ∈ K, L (Γ.rot.symm (Γ.flip d)) = L d) {c' L' : D → G}
    (hc' : IsCrossingFlat Γ c') (hLr' : ∀ d, L' d = c' d * L' (Γ.rot.symm d))
    (hLK' : ∀ d ∈ K, L' (Γ.rot.symm (Γ.flip d)) = L' d) {e e' : D}
    (he : L (Γ.rot.symm (Γ.flip e)) ≠ L e) (he' : L' (Γ.rot.symm (Γ.flip e')) ≠ L' e')
    (hjoin : ∀ d, Joined Γ K (Γ.vert d) (Γ.vert (Γ.flip d)))
    (hee : Joined Γ K (Γ.vert e) (Γ.vert e')) :
    SameRegion Γ K (Γ.face e) (Γ.face e') := by
  let M : D → G × G := fun d => (L d, L' d)
  have hψ : Γ.IsFlat fun d => (M d)⁻¹ * M (Γ.rot.symm (Γ.flip d)) :=
    isFlat_cornerShift (c := fun d => (c d, c' d)) (fun d => Prod.ext (hc.flip d) (hc'.flip d))
      fun d => Prod.ext (eq_mul_inv_of_mul_eq (hLr d).symm) (eq_mul_inv_of_mul_eq (hLr' d).symm)
  exact sameRegion_of_ne_one hKflip hK hψ (fun d hd => by simp [M, hLK d hd, hLK' d hd])
    (fun h => he (inv_mul_eq_one.1 (congrArg Prod.fst h)).symm)
    (fun h => he' (inv_mul_eq_one.1 (congrArg Prod.snd h)).symm) hjoin hee

omit [Finite G] in
/-- When a killing set of edges spans the components, a parity of the corners that is constant
along the sides in the set and around the vertices off it is constant along every face. -/
theorem parity_rot_symm_flip (hKflip : ∀ d ∈ K, Γ.flip d ∈ K) (hK : Kills Γ K)
    (hjoin : ∀ d, Joined Γ K (Γ.vert d) (Γ.vert (Γ.flip d))) {θ : D → ZMod 2}
    (hθK : ∀ d ∈ K, θ (Γ.rot.symm (Γ.flip d)) = θ d)
    (hoff : ∀ d, d ∉ K → θ (Γ.rot.symm d) = θ d) (d : D) :
    θ (Γ.rot.symm (Γ.flip d)) = θ d := by
  classical
  have := Fintype.ofFinite D
  let a : D → ZMod 2 := fun d => θ d + θ (Γ.rot.symm d)
  have hasupp : ∀ d, a d ≠ 0 → d ∈ K := fun d hd => by
    by_contra hdK
    exact hd (by simp only [a, hoff d hdK, CharTwo.add_self_eq_zero])
  have hasym : ∀ d, a (Γ.flip d) = a d := fun d => by
    by_cases hd : d ∈ K
    · have h1 := hθK (Γ.flip d) (hKflip d hd)
      rw [Γ.flip_flip] at h1
      simp only [a, hθK d hd, h1, add_comm]
    · have hz : ∀ x ∉ K, a x = 0 := fun x hx => by_contra fun h => hx (hasupp x h)
      rw [hz d hd, hz _ fun h => hd (by simpa [Γ.flip_flip] using hKflip _ h)]
  obtain ⟨T, hT⟩ := exists_fill hKflip hK a hasym hasupp fun v => by
    simp only [a, Finset.sum_add_distrib, Finset.sum_filter]
    rw [← Equiv.sum_comp Γ.rot (fun d => if Γ.vert d = v then θ (Γ.rot.symm d) else 0)]
    simp only [vert_rot_eq, Equiv.symm_apply_apply, CharTwo.add_self_eq_zero]
  have hv : Γ.vert (Γ.rot.symm (Γ.flip d)) = Γ.vert (Γ.flip d) := by
    rw [← vert_rot_eq Γ (Γ.rot.symm (Γ.flip d)), Equiv.apply_symm_apply]
  have h := corner_eq_of_joined (K := K) (f := fun x => θ x + T (Γ.face x))
    (fun x => by
      have hx : T (Γ.face (Γ.flip x)) = T (Γ.face x) + a x := by
        rw [← hT x, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [← face_flip_eq Γ, hx]
      simp only [a]
      rw [show θ (Γ.rot.symm x) + (T (Γ.face x) + (θ x + θ (Γ.rot.symm x))) =
        θ (Γ.rot.symm x) + θ (Γ.rot.symm x) + (θ x + T (Γ.face x)) by abel,
        CharTwo.add_self_eq_zero, zero_add])
    (fun x hx => by simp only [hθK x hx, face_rot_symm_flip])
    (a := Γ.rot.symm (Γ.flip d)) (b := d)
    (by rw [hv]; exact Joined.symm hKflip (hjoin d))
  simpa only [face_rot_symm_flip, add_left_inj] using h

omit [Finite G] in
/-- Outside the faces of a set whose edges lie in `K`, regions of `K` do not leave the set. -/
theorem face_mem_iff_of_sameRegion {S : Set F}
    (hSK : ∀ d, Γ.face d ∈ S ∨ Γ.face (Γ.flip d) ∈ S → d ∈ K) {a b : D}
    (h : SameRegion Γ K (Γ.face a) (Γ.face b)) : Γ.face a ∈ S ↔ Γ.face b ∈ S := by
  classical
  refine decide_eq_decide.1 (corner_eq_of_sameRegion (f := fun x => decide (Γ.face x ∈ S))
    (fun x => by simp only [face_rot_symm_flip]) (fun x hx => ?_) h)
  simp only [← face_flip_eq Γ, decide_eq_decide]
  exact iff_of_false (fun h => hx (hSK x (Or.inr h))) fun h => hx (hSK x (Or.inl h))

/-- A function on the darts that does not change round a vertex takes one value there. -/
theorem eq_of_vert_eq_of_rot {β : Type*} {f : D → β} {a b : D} (h : Γ.vert a = Γ.vert b)
    (hrot : ∀ x, Γ.vert x = Γ.vert b → f (Γ.rot.symm x) = f x) : f a = f b := by
  classical
  have := apply_eq_of_sameCycle (f := Γ.rot)
    (g := fun x => if Γ.vert x = Γ.vert b then f x else f b) (fun x => by
      rw [vert_rot_eq]
      by_cases hx : Γ.vert x = Γ.vert b
      · simp only [if_pos hx]
        rw [← hrot (Γ.rot x) (by rw [vert_rot_eq, hx]), Equiv.symm_apply_apply]
      · simp only [if_neg hx]) ((Γ.vert_eq_iff a b).1 h)
  simpa [h] using this

omit [Finite G] in
/-- Two flat labellings with corner potentials that are constant along the faces off `X` differ
by a gauge transformation on the edges at the vertices away from `X`. -/
theorem exists_gauge_eq_of_corners {X : Set F} {l l' L L' : D → G} (hl : IsCrossingFlat Γ l)
    (hl' : IsCrossingFlat Γ l') (hL : ∀ d, L d = l d * L (Γ.rot.symm d))
    (hL' : ∀ d, L' d = l' d * L' (Γ.rot.symm d))
    (hc : ∀ d, Γ.face d ∉ X → L (Γ.rot.symm (Γ.flip d)) = L d)
    (hc' : ∀ d, Γ.face d ∉ X → L' (Γ.rot.symm (Γ.flip d)) = L' d) :
    ∃ g : F → G, ∀ d d₀, Γ.edge d₀ = Γ.edge d →
      (∀ x, Γ.vert x = Γ.vert d₀ → Γ.face x ∉ X) → gauge Γ g l d = l' d := by
  classical
  let val : (D → G) → F → G := fun M p => M (Function.surjInv Γ.face_surjective p)
  have hval : ∀ M : D → G, (∀ d, Γ.face d ∉ X → M (Γ.rot.symm (Γ.flip d)) = M d) →
      ∀ d, Γ.face d ∉ X → val M (Γ.face d) = M d := fun M hM d hd => by
    have h := apply_eq_of_sameCycle (f := Γ.rot⁻¹ * Γ.flip)
      (g := fun x => if Γ.face x ∈ X then 1 else M x) (fun x => by
        by_cases hx : Γ.face x ∈ X
        · simp [hx, face_rot_symm_flip]
        · simp [hx, face_rot_symm_flip, hM x hx])
      ((Γ.face_eq_iff _ d).1 (Function.surjInv_eq Γ.face_surjective (Γ.face d)))
    simpa [val, hd, Function.surjInv_eq Γ.face_surjective] using h
  refine ⟨val L' * (val L)⁻¹, fun d d₀ hd₀ hX => ?_⟩
  have hg : gauge Γ (val L' * (val L)⁻¹) l d₀ = l' d₀ := by
    have h1 := hX d₀ rfl
    have h2 := hX (Γ.rot.symm d₀)
      (vert_rot_symm_eq d₀)
    simp only [gauge, Pi.mul_apply, Pi.inv_apply, face_flip_eq Γ d₀, hval L hc _ h1,
      hval L' hc' _ h1, hval L hc _ h2, hval L' hc' _ h2]
    rw [hL d₀, hL' d₀]
    group
  rcases (Γ.edge_eq_iff d₀ d).1 hd₀ with rfl | rfl
  · exact hg
  · simp only [gauge] at hg ⊢
    rw [Γ.flip_flip, hl.flip, hl'.flip, ← hg]
    group

/-- A set of edges whose ends only meet faces of a set `S` that lies in a disc has a gauge
region. -/
theorem exists_isGaugeRegion (hΓ : Γ.IsTrivalent) {S : Set F} (hS : Γ.LiesInDisc S)
    (G : Type*) [Group G] [Finite G] (A : Set E)
    (hA : ∀ d, Γ.edge d ∈ A → ∀ d', Γ.vert d' = Γ.vert d → Γ.face d' ∈ S) :
    ∃ (Fc : Set F) (W : Set E), IsGaugeRegion Γ G A Fc W := by
  classical
  have := Fintype.ofFinite D
  obtain ⟨K, hKflip, hSK, hK, hspan⟩ := exists_kills_spanning hS
  choose L hLr hLK using fun c : {c : D → G // IsCrossingFlat Γ c} =>
    exists_cornerPotential hΓ (· ∈ K) (fun _ h => hK.exists_potential hKflip h) c.2
  have hjoin : ∀ d, Joined Γ K (Γ.vert d) (Γ.vert (Γ.flip d)) :=
    fun d => hspan Γ.flip (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) d
  -- the class of a vertex for joining
  let r : Setoid V := ⟨Joined Γ K, fun _ => Relation.ReflTransGen.refl, Joined.symm hKflip,
    fun h h' => Relation.ReflTransGen.trans h h'⟩
  let cls : D → Quotient r := fun d => Quotient.mk r (Γ.vert d)
  have hclsr : ∀ d, cls (Γ.rot.symm d) = cls d := fun d => by simp only [cls, vert_rot_symm_eq]
  have hclsφ : ∀ d, cls (Γ.rot.symm (Γ.flip d)) = cls d := fun d =>
    (hclsr _).trans (Quotient.sound (Joined.symm hKflip (hjoin d)))
  -- corners at which some potential jumps along the face, and the faces of their regions
  let J : D → Prop := fun e => ∃ c, L c (Γ.rot.symm (Γ.flip e)) ≠ L c e
  let X : Set F := {p | ∃ e, J e ∧ SameRegion Γ K (Γ.face e) p}
  have hJS : ∀ d, Γ.face d ∈ S → Γ.face d ∉ X := fun d hd ⟨e, ⟨c, hc⟩, he⟩ =>
    hc (hLK c e (hSK e (Or.inl ((face_mem_iff_of_sameRegion hSK he).2 hd))))
  have hconst : ∀ c d, Γ.face d ∉ X → L c (Γ.rot.symm (Γ.flip d)) = L c d := fun c d hd => by
    by_contra h
    exact hd ⟨d, ⟨c, h⟩, Relation.EqvGen.refl _⟩
  have huniq : ∀ e e', J e → J e' → cls e = cls e' → SameRegion Γ K (Γ.face e) (Γ.face e') := by
    rintro e e' ⟨c, hc⟩ ⟨c', hc'⟩ h
    exact sameRegion_of_defects hKflip hK c.2 (hLr c) (hLK c) c'.2 (hLr c') (hLK c') hc hc'
      hjoin (Quotient.exact h)
  let In : Set V := {v | ∀ d, Γ.vert d = v → Γ.face d ∉ X}
  have hAin : ∀ d, Γ.edge d ∈ A → Γ.vert d ∈ In :=
    fun d hd d' hd' => hJS d' (hA d hd d' hd')
  refine ⟨{p | ∀ d, Γ.face d = p → Γ.vert d ∈ In}, {x | ∃ d, Γ.edge d = x ∧ Γ.vert d ∈ In},
    ⟨fun x hx => ?_, fun d hd d' hd' => ?_, fun l l' hl hl' hagree => ?_,
      fun l l' hl hl' => ?_⟩⟩
  · obtain ⟨d, rfl⟩ := Γ.edge_surjective x
    exact ⟨d, rfl, hAin d hx⟩
  · exact ⟨d', rfl, hd' ▸ hd d rfl⟩
  · -- a change inside `A` is a gauge transformation supported off the exceptional faces
    let l₀ := L ⟨l, hl⟩
    let l₁ := L ⟨l', hl'⟩
    let Y : Quotient r → G := fun q =>
      if h : ∃ e, J e ∧ cls e = q then (l₁ h.choose)⁻¹ * l₀ h.choose else 1
    let k : D → G := fun d => l₁ d * Y (cls d) * (l₀ d)⁻¹
    have hk : ∀ d, l' d * k (Γ.rot.symm d) = k d * l d := fun d => by
      simp only [k, hclsr]
      rw [show l₁ d = l' d * l₁ (Γ.rot.symm d) from hLr _ d,
        show l₀ d = l d * l₀ (Γ.rot.symm d) from hLr _ d]
      group
    have hkK : ∀ d ∈ K, k (Γ.rot.symm (Γ.flip d)) = k d := fun d hd => by
      simp only [k, l₀, l₁, hclsφ, hLK _ d hd]
    let θ : D → ZMod 2 := fun d => if k d = 1 then 1 else 0
    have hoff : ∀ d, Γ.edge d ∉ A → θ (Γ.rot.symm d) = θ d := fun d hd => by
      have h := hk d
      rw [hagree d hd] at h
      exact if_congr (eq_one_iff_of_mul_eq h) rfl rfl
    have hθface : ∀ d, θ (Γ.rot.symm (Γ.flip d)) = θ d :=
      parity_rot_symm_flip hKflip hK hjoin (fun x hx => by simp only [θ, hkK x hx])
        fun x hx => hoff x fun h => hx (hSK x (Or.inl (hA x h x rfl)))
    have hkX : ∀ d, Γ.face d ∈ X → k d = 1 := by
      rintro d ⟨e, he, hed⟩
      have hce : cls e = cls d := corner_eq_of_sameRegion hclsφ (fun x _ => hclsr x) hed
      have hex : ∃ e', J e' ∧ cls e' = cls d := ⟨e, he, hce⟩
      have hk1 : k hex.choose = 1 := by
        simp only [k, Y, hex.choose_spec.2, dif_pos hex]
        group
      have hreg : SameRegion Γ K (Γ.face hex.choose) (Γ.face d) :=
        (huniq _ _ hex.choose_spec.1 he (hex.choose_spec.2.trans hce.symm)).trans _ _ _ hed
      have h : θ hex.choose = θ d := corner_eq_of_sameRegion hθface
        (fun x hx => hoff x fun h => hx (hSK x (Or.inl (hA x h x rfl)))) hreg
      simp only [θ, hk1, if_true] at h
      by_contra hd
      simp [hd] at h
    have hkface : ∀ d, k (Γ.rot.symm (Γ.flip d)) = k d := fun d => by
      by_cases hd : Γ.face d ∈ X
      · rw [hkX d hd, hkX _ (by rwa [face_rot_symm_flip])]
      · simp only [k, l₀, l₁, hclsφ, hconst _ d hd]
    have hkd : ∀ d, k (Function.surjInv Γ.face_surjective (Γ.face d)) = k d := fun d =>
      apply_eq_of_sameCycle (fun x => hkface x)
        ((Γ.face_eq_iff _ d).1 (Function.surjInv_eq Γ.face_surjective _))
    refine ⟨fun p => k (Function.surjInv Γ.face_surjective p), fun p hp => ?_, funext fun d => ?_⟩
    · simp only [Set.mem_ofPred_eq, In, not_forall, not_not] at hp
      obtain ⟨d, rfl, d₁, hd₁, hd₁X⟩ := hp
      have hnA : ∀ x, Γ.vert x = Γ.vert d → Γ.edge x ∉ A := fun x hx hxA =>
        hAin x hxA d₁ (hd₁.trans hx.symm) hd₁X
      have h : θ d₁ = θ d := eq_of_vert_eq_of_rot hd₁ fun x hx => hoff x (hnA x hx)
      change k (Function.surjInv Γ.face_surjective (Γ.face d)) = 1
      rw [hkd]
      simp only [if_true, θ, hkX d₁ hd₁X] at h
      by_contra hd
      simp [hd] at h
    · simp only [gauge, hkd, face_flip_eq Γ d]
      rw [← hk d, mul_inv_cancel_right]
  · -- two flat labellings differ by a gauge transformation near the inner vertices
    obtain ⟨g, hg⟩ := exists_gauge_eq_of_corners hl hl' (hLr ⟨l, hl⟩) (hLr ⟨l', hl'⟩)
      (hconst _) (hconst _)
    exact ⟨g, fun d ⟨d₀, hd₀, hd₀In⟩ => hg d d₀ hd₀ hd₀In⟩

/-- The edges of a set of edges and vertices have a gauge region when the closed faces that meet
the set lie in a disc. -/
theorem exists_isGaugeRegion_of_meeting (hΓ : Γ.IsTrivalent) (G : Type*) [Group G] [Finite G]
    (A : Set (E ⊕ V)) (hA : Γ.LiesInDisc {p | ∃ d d', Γ.face d = p ∧ Γ.vert d' = Γ.vert d ∧
      (Sum.inl (Γ.edge d') ∈ A ∨ Sum.inr (Γ.vert d) ∈ A)}) :
    ∃ (Fc : Set F) (W : Set E), IsGaugeRegion Γ G {e | Sum.inl e ∈ A} Fc W :=
  exists_isGaugeRegion hΓ hA G _ fun d hd d' hd' => ⟨d', d, rfl, hd'.symm, Or.inl hd⟩

end LatticeConjectures.Surface
