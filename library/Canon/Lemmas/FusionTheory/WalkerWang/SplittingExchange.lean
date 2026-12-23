/-
Two visits at a splitting vertex in the two orders.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingExchangeEnd
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingReverse

/-!
# Two strings on two visits at a splitting vertex

Two visits whose chords of one sheet do not interleave, and of which neither starts on the leg on
which the other ends, may be applied in either order: the two products of their matrices differ by
the exchange of the two strings on the legs that they share. With one of the visits read backwards
the same holds for a product with an adjoint, when one starts where the other ends.

## Main results

* `FusionTheory.SplittingVertex.sum_matrix_mul_matrix_eq_exchange`
* `FusionTheory.SplittingVertex.sum_matrix_mul_star_matrix_eq_exchange`
-/

open CategoryTheory MonoidalCategory BraidSlide

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

universe u

namespace FusionTheory

namespace SplittingVertex

/-- A visit meets the middle of its first leg in the sheet `o` and that of its last in `oz`, and
meets no other middle. -/
def Visit.EndSheets {x z : Stop} (v : Visit x z) (o oz : Bool) : Prop :=
  ∀ c ∈ v.chords, (c.src.corner = false → c.src.leg = x.leg ∧ c.over = o) ∧
    (c.tgt.corner = false → c.tgt.leg = z.leg ∧ c.over = oz)

/-- Reversing a visit exchanges the sheets at its two ends. -/
theorem Visit.EndSheets.reverse {x z : Stop} {v : Visit x z} {o oz : Bool}
    (h : v.EndSheets o oz) : v.reverse.EndSheets oz o := by
  intro c hc
  rw [Visit.chords_reverse, List.mem_reverse, List.mem_map] at hc
  obtain ⟨c, hc, rfl⟩ := hc
  exact ⟨(h c hc).2, (h c hc).1⟩

/-- Whether chords interleave does not depend on their orientation. -/
theorem Chord.NoCross.reverse {c c' : Chord} (h : c.NoCross c') :
    c.NoCross c'.reverse := fun ho =>
  let ⟨⟨h₁, h₂, h₃, h₄⟩, hn⟩ := h ho
  ⟨⟨h₂, h₁, h₄, h₃⟩, hn.symm⟩

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-! ### The identity of the moves -/

/-- **The moves of two visits in the two orders** differ by the steps at the two ends. -/
theorem besideHom_exchange {s t : M} (F : Frame M) {a z a' z' : Leg} {i iz i' iz' : ℕ}
    {o oz o' oz' : Bool} (v : Visit ⟨a, false, i⟩ ⟨z, false, iz⟩)
    (v' : Visit ⟨a', false, i'⟩ ⟨z', false, iz'⟩) (hv : v.EndSheets o oz)
    (hv' : v'.EndSheets o' oz') (hnc : ∀ c ∈ v.chords, ∀ c' ∈ v'.chords, c.NoCross c')
    (hz' : z' ≠ a) (hz : z ≠ a')
    (h₁ : standWord T t s F (standSlot a (gap (⟨z', false, iz'⟩ : Stop).pos)).swap = _)
    (h₂ : standWord T s t F (standSlot a' (gap (⟨z, false, iz⟩ : Stop).pos)).swap = _) :
    (v'.besideHom B s t a F).hom ≫
        (swapPair (simpleObj T s) (simpleObj T t) (standSlot a (gap (⟨z', false, iz'⟩ : Stop).pos))
          [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
        eqToHom h₁ ≫ (v.besideHom B t s z' F).hom =
      endMove B s t F o o' ⟨a, false, i⟩ ⟨a', false, i'⟩ ≫
        ((v.besideHom B t s a' F).hom ≫
          (swapPair (simpleObj T t) (simpleObj T s)
            (standSlot a' (gap (⟨z, false, iz⟩ : Stop).pos))
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
          eqToHom h₂ ≫ (v'.besideHom B s t z F).hom) ≫
        endMove B s t F oz oz' ⟨z, false, iz⟩ ⟨z', false, iz'⟩ := by
  let _ := B.braidedCategory
  let A : Stop := ⟨a, false, i⟩
  let A' : Stop := ⟨a', false, i'⟩
  let Z : Stop := ⟨z, false, iz⟩
  let Z' : Stop := ⟨z', false, iz'⟩
  have hk : chainEnd A.key v.links = Z.key := v.chainEnd_links
  have hk' : chainEnd A'.key v'.links = Z'.key := v'.chainEnd_links
  have e₁ : slotOf (restKey a) Z'.key = slotOf A.key Z'.key :=
    slotOf_restKey_left (fun _ => hz') i
  have e₂ : slotOf A.key Z'.key = slotOf A.key (restKey z') :=
    slotOf_restKey_right (fun _ => Ne.symm hz') iz'
  have e₃ : slotOf Z.key (restKey a') = slotOf Z.key A'.key :=
    (slotOf_restKey_right (fun _ => hz) i').symm
  have e₄ : slotOf Z.key A'.key = slotOf (restKey z) A'.key :=
    (slotOf_restKey_left (fun _ => Ne.symm hz) iz).symm
  -- the squares
  have sLK : ∀ x ∈ links A.key v.links, ∀ y ∈ links A'.key v'.links, SquareOK slotOf x y := by
    intro x hx y hy
    obtain ⟨c, hc, rfl⟩ := v.exists_of_mem_links hx
    obtain ⟨c', hc', rfl⟩ := v'.exists_of_mem_links hy
    exact squareOK_of_noCross (hnc c hc c' hc')
  have sσ : ∀ y ∈ links A'.key v'.links, SquareOK slotOf (!o', restKey a, A.key) y := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := v'.exists_of_mem_links hy
    exact (squareOK_restKey_left i
      (fun h _ => ((hv' c hc).1 h).2 ▸ Bool.not_ne_self _)
      fun h h' => absurd (((hv' c hc).2 h).1.symm.trans h') hz').1
  have sρ : ∀ x ∈ links A.key v.links, SquareOK slotOf x (!o, restKey a', A'.key) := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := v.exists_of_mem_links hx
    exact (squareOK_restKey_right i'
      (fun h _ => ((hv c hc).1 h).2 ▸ Bool.not_ne_self _)
      fun h h' => absurd (((hv c hc).2 h).1.symm.trans h') hz).1
  have sπ : ∀ y ∈ links A'.key v'.links,
      SquareOK slotOf (!oz', chainEnd A.key v.links, restKey z) y := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := v'.exists_of_mem_links hy
    rw [hk]
    exact (squareOK_restKey_left iz
      (fun h h' => absurd (((hv' c hc).1 h).1.symm.trans h') (Ne.symm hz))
      fun h _ => ((hv' c hc).2 h).2 ▸ Bool.not_ne_self _).2
  have sτ : ∀ x ∈ links A.key v.links,
      SquareOK slotOf x (!oz, chainEnd A'.key v'.links, restKey z') := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := v.exists_of_mem_links hx
    rw [hk']
    exact (squareOK_restKey_right iz'
      (fun h h' => absurd (((hv c hc).1 h).1.symm.trans h') (Ne.symm hz'))
      fun h _ => ((hv c hc).2 h).2 ▸ Bool.not_ne_self _).2
  have core := chainSecond_comp_chainFirst (simpleObj T s) (simpleObj T t)
    [simpleObj T (F .fst), simpleObj T (F .snd)] gapFirst_slotOf gapSecond_slotOf sLK sσ sρ sπ sτ
    (by rw [hk']; exact e₁) (by rw [hk']; exact e₂) (by rw [hk]; exact e₃) (by rw [hk]; exact e₄)
  -- the slots of the middle configurations
  have p₁ : standSlot a (gap Z'.pos) = slotOf A.key (restKey z') :=
    (standSlot_eq a Z').trans (e₁.trans e₂)
  have q₁ : standSlot a' (gap Z.pos) = (slotOf (chainEnd A.key v.links) (restKey a')).swap := by
    rw [hk, swap_slotOf (Z.key_ne_restKey _), standSlot_eq]
  have q₂ : slotOf Z.key (restKey z') = slotOf (chainEnd A.key v.links) (restKey z') := by rw [hk]
  -- the moves of the visits as chains
  have ev' : ∀ d h h', (v'.besideHom B s t d F).hom = eqToHom h ≫
      (chainSecond (simpleObj T s) (simpleObj T t) [simpleObj T (F .fst), simpleObj T (F .snd)]
        slotOf (restKey d) A'.key v'.links).hom ≫ eqToHom h' := fun d h h' => by
    rw [← v'.eqToHom_comp_besideHom B s t d F h.symm h', eqToHom_trans_assoc]
    simp
  rw [ev' a (congrArg (standWord T s t F) (standSlot_eq a A'))
      (congrArg (standWord T s t F) (by rw [hk', standSlot_eq a Z'])),
    ev' z (congrArg (standWord T s t F) (standSlot_eq z A'))
      (congrArg (standWord T s t F) (by rw [hk', standSlot_eq z Z'])),
    endMove, endMove, swapPair_congr (simpleObj T s) (simpleObj T t) _ p₁,
    swapPair_congr (simpleObj T t) (simpleObj T s) _ q₁,
    moveFirst_congr _ _ _ _ _ (p' := slotOf (restKey z) (chainEnd A'.key v'.links))
      (q' := slotOf (chainEnd A.key v.links) (chainEnd A'.key v'.links))
      (congrArg (slotOf (restKey z)) hk'.symm) (by rw [hk, hk']),
    moveSecond_congr _ _ _ _ _ (p := slotOf Z.key Z'.key)
      (p' := slotOf (chainEnd A.key v.links) (chainEnd A'.key v'.links))
      (q' := slotOf (chainEnd A.key v.links) (restKey z')) (by rw [hk, hk']) (by rw [hk]),
    swapPair_congr (simpleObj T s) (simpleObj T t) _ q₂]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [v.swapPair_comp_besideHom B s t z' F _ (congrArg (standWord T t s F) (by
      rw [hk, swap_slotOf (Z.key_ne_restKey _), standSlot_eq]))]
  rw [reassoc_of% v.swapPair_comp_besideHom B s t a' F _ (congrArg (standWord T t s F) q₁.symm)]
  dsimp only [A, A', Z, Z'] at core ⊢
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% swapPair_comp_swapPair]
  simp only [eqToHom_trans_assoc]
  refine congrArg₂ (· ≫ ·) rfl ?_
  rw [reassoc_of% core]

/-- The moves of a visit between the middles of two legs beside a standing end. -/
noncomputable def Visit.midBeside (s t : M) (d : Leg) (F : Frame M) {a z : Leg} {i iz : ℕ}
    (v : Visit ⟨a, false, i⟩ ⟨z, false, iz⟩) :
    standWord T s t F (standSlot d (gap (a, true))) ≅
      standWord T s t F (standSlot d (gap (z, true))) :=
  eqToIso (by rw [Stop.pos_mid]) ≪≫ v.besideHom B s t d F ≪≫ eqToIso (by rw [Stop.pos_mid])

/-- The moves beside a standing end act on the moving end alone. -/
theorem Visit.stand_comp_midBeside {s t : M} (d : Leg) {e : M} {F : Frame M}
    (j : StandJunction T s d e F) {a z : Leg} {i iz : ℕ}
    (v : Visit ⟨a, false, i⟩ ⟨z, false, iz⟩)
    (f : simpleObj T (F.set d e .root) ⟶ frameWord T (simpleObj T t) (F.set d e) (gap (a, true))) :
    stand d j f ≫ (v.midBeside B s t d F).hom =
      stand d j (f ≫ (v.midWalk.hom B (simpleObj T t) (F.set d e .fst) (F.set d e .snd)).hom) := by
  cases a <;> cases z <;>
    exact (congrArg (stand d j f ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))).trans
      ((v.stand_comp_besideHom B d j f).trans
        (congrArg (fun e => stand d j (f ≫ Iso.hom e)) (v.walk_hom B _ _ _).symm))

/-! ### The matrices -/

/-- The coefficient of the exchange at the start, between states with two junctions. -/
noncomputable def startCoeff (σ : Bool) {s t : M} {a a' : Leg} {F : Frame M}
    (D : Double T s t a' a F) (D₁ : Double T t s a a' F) : ℂ :=
  if D₁.2.2.state = D.2.2.state then
    legExchange B σ s t a a' (D₁.2.1.toSigma, D₁.2.2.junction) (D.2.1.toSigma, D.2.2.junction)
  else 0

/-- **The product of the matrices of two visits in the two orders, on states with two junctions.**
-/
theorem pairMatrix_eq_sum_exchange {s t : M} {F : Frame M} {a z a' z' : Leg} {i iz i' iz' : ℕ}
    {o oz o' oz' : Bool} (v : Visit ⟨a, false, i⟩ ⟨z, false, iz⟩)
    (v' : Visit ⟨a', false, i'⟩ ⟨z', false, iz'⟩) (hv : v.EndSheets o oz)
    (hv' : v'.EndSheets o' oz') (hnc : ∀ c ∈ v.chords, ∀ c' ∈ v'.chords, c.NoCross c')
    (hz' : z' ≠ a) (hz : z ≠ a') (D : Double T s t a' a F) (D' : Double T t s z z' F) :
    pairMatrix B hz' v'.midWalk v.midWalk D D' =
      ∑ D₁ : Double T t s a a' F, ∑ D₁' : Double T s t z' z F,
        startCoeff B (exchangeSense (decide (i < i')) (decide (a = .root)) o o') D D₁ *
          pairMatrix B hz v.midWalk v'.midWalk D₁ D₁' *
          startCoeff B (exchangeSense (decide (iz < iz')) (decide (z = .root)) oz oz') D₁' D' := by
  have hL := phase_smul_doubleVec_comp_pair B hz' v'.midWalk v.midWalk
    (v'.midBeside B s t a F) (fun j f => v'.stand_comp_midBeside B a j f)
    (v.midBeside B t s z' F) (fun j f => v.stand_comp_midBeside B z' j f)
  have hR := phase_smul_doubleVec_comp_pair (s := t) (t := s) (F := F) B hz v.midWalk v'.midWalk
    (v.midBeside B t s a' F) (fun j f => v.stand_comp_midBeside B a' j f)
    (v'.midBeside B s t z F) (fun j f => v'.stand_comp_midBeside B z j f)
  have hm : (v'.midBeside B s t a F).hom ≫ (regroupIso s t F hz').hom ≫
      (v.midBeside B t s z' F).hom =
      (eqToHom (congrArg (fun g => standWord T s t F (standSlot a (gap g)))
          (Stop.pos_mid a' i').symm) ≫ endMove B s t F o o' ⟨a, false, i⟩ ⟨a', false, i'⟩ ≫
        eqToHom (congrArg (fun g => standWord T t s F (standSlot a' (gap g)))
          (Stop.pos_mid a i))) ≫
        ((v.midBeside B t s a' F).hom ≫ (regroupIso t s F hz).hom ≫
          (v'.midBeside B s t z F).hom) ≫
        (eqToHom (congrArg (fun g => standWord T s t F (standSlot z (gap g)))
            (Stop.pos_mid z' iz').symm) ≫ endMove B s t F oz oz' ⟨z, false, iz⟩ ⟨z', false, iz'⟩ ≫
          eqToHom (congrArg (fun g => standWord T t s F (standSlot z' (gap g)))
            (Stop.pos_mid z iz))) := by
    have g₁ : standSlot a (gap (z', true)) = standSlot a (gap (⟨z', false, iz'⟩ : Stop).pos) := by
      rw [Stop.pos_mid]
    have g₂ : standSlot a' (gap (z, true)) = standSlot a' (gap (⟨z, false, iz⟩ : Stop).pos) := by
      rw [Stop.pos_mid]
    have k : ∀ (d e : Leg), d ≠ e → ∀ k, (standSlot d (gap (e, true))).swap =
        standSlot e (gap (⟨d, false, k⟩ : Stop).pos) := fun d e hde k => by
      cases d <;> cases e <;> first | exact absurd rfl hde | rfl
    have k' : ∀ (d e : Leg), d ≠ e → (standSlot d (gap (e, true))).swap =
        standSlot e (gap (d, true)) := fun d e hde => by
      cases d <;> cases e <;> first | exact absurd rfl hde | rfl
    have h₁ := k a z' (Ne.symm hz') i
    have h₂ := k a' z (Ne.symm hz) i'
    rw [g₁] at h₁
    rw [g₂] at h₂
    rw [regroupIso_hom s t F hz' (congrArg (standWord T t s F) (k' a z' (Ne.symm hz'))),
      regroupIso_hom t s F hz (congrArg (standWord T s t F) (k' a' z (Ne.symm hz))),
      swapPair_congr _ _ _ g₁, swapPair_congr _ _ _ g₂]
    simp only [Visit.midBeside, Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [reassoc_of% besideHom_exchange B F v v' hv hv' hnc hz' hz (congrArg (standWord T t s F) h₁)
      (congrArg (standWord T s t F) h₂)]
  have h1 := hL D
  rw [hm] at h1
  rw [← Category.assoc (doubleVec D), doubleVec_comp_endMove, Preadditive.sum_comp,
    Finset.smul_sum] at h1
  have h2 : ∑ D₁ : Double T t s a a' F, ∑ D₁' : Double T s t z' z F, ∑ D₂ : Double T t s z z' F,
      (startCoeff B (exchangeSense (decide (i < i')) (decide (a = .root)) o o') D D₁ *
          pairMatrix B hz v.midWalk v'.midWalk D₁ D₁' *
          startCoeff B (exchangeSense (decide (iz < iz')) (decide (z = .root)) oz oz') D₁' D₂) •
        doubleVec D₂ =
      ∑ D₂, pairMatrix B hz' v'.midWalk v.midWalk D D₂ • doubleVec D₂ := by
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun D₁ _ => ?_
    rw [Linear.smul_comp, smul_comm, ← Category.assoc, ← Linear.smul_comp,
      mul_comm (v'.midWalk.phase B t), hR, Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun D₁' _ => ?_
    rw [Linear.smul_comp, doubleVec_comp_endMove, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun D₂ _ => ?_
    rw [smul_smul, smul_smul]
    rfl
  have h3 := congrArg (· ≫ adjointHom (doubleVec D')) h2
  simp only [Preadditive.sum_comp, Linear.smul_comp, doubleVec_comp_adjointHom, smul_smul,
    ← Finset.sum_smul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h3
  exact (eq_of_smul_id_eq h3).symm

/-- The label of a leg in a state. -/
def legLabel : Leg → (Σ a b c, T.V a b c) → M
  | .root, y => y.2.2.1
  | .fst, y => y.1
  | .snd, y => y.2.1

/-- The frame of a state with two junctions. -/
theorem frame_apply {s t : M} {d₁ d₂ : Leg} {F : Frame M} (D : Double T s t d₁ d₂ F) (l : Leg) :
    F l = if l = d₂ then outerOf d₂ D.2.1.toSigma
      else if l = d₁ then outerOf d₁ D.2.2.junction else legLabel l D.2.2.state := by
  cases d₁ <;> cases d₂ <;> cases l <;> obtain ⟨e, j, d, jt, st⟩ := D <;> rfl

variable {B}

/-- Two ends before an exchange at the start, from the two after it. -/
theorem exists_double_of_legExchange_left {σ : Bool} {s t : M} {a a' : Leg} {F : Frame M}
    (D₁ : Double T t s a a' F) {j k : Σ a b c, T.V a b c}
    (hne : legExchange B σ s t a a' (D₁.2.1.toSigma, D₁.2.2.junction) (j, k) ≠ 0) :
    ∃ D : Double T s t a' a F,
      D.2.2.state = D₁.2.2.state ∧ D.2.1.toSigma = j ∧ D.2.2.junction = k := by
  by_cases h : a = a'
  · subst h
    rw [legExchange, if_pos rfl, star_ne_zero] at hne
    cases a <;>
      obtain ⟨⟨u, w⟩, ⟨X, x, y⟩, ⟨X', x', y'⟩, h₁, h₂⟩ := exists_of_liftBlocks_ne_zero hne <;>
      obtain ⟨e₁, k₁, d, j₁, st⟩ := D₁ <;>
      simp only [pairJunctions, Function.comp_apply, Prod.swap_prod_mk, StandJunction.toSigma,
        Tree.junction, Prod.mk.injEq] at h₁ h₂ <;>
      obtain ⟨h₁, h₁'⟩ := h₁ <;> cases h₁ <;> cases h₁' <;>
      obtain ⟨rfl, rfl⟩ := h₂
    · exact ⟨⟨X', x', _, y', st⟩, rfl, rfl, rfl⟩
    · exact ⟨⟨X', y', _, x', st⟩, rfl, rfl, rfl⟩
    · exact ⟨⟨X', y', _, x', st⟩, rfl, rfl, rfl⟩
  · rw [legExchange, if_neg h] at hne
    have e := (ite_ne_right_iff.1 hne).1
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e
    exact ⟨regroup h D₁, regroup_state h D₁, (regroup_stand h D₁).trans e.2,
      (regroup_junction h D₁).trans e.1⟩

/-- Two ends after an exchange at the start, from the two before it. -/
theorem exists_double_of_legExchange_right {σ : Bool} {s t : M} {a a' : Leg} {F : Frame M}
    (D : Double T s t a' a F) {k₁ j₁ : Σ a b c, T.V a b c}
    (hne : legExchange B σ s t a a' (k₁, j₁) (D.2.1.toSigma, D.2.2.junction) ≠ 0) :
    ∃ D₁ : Double T t s a a' F,
      D₁.2.2.state = D.2.2.state ∧ D₁.2.1.toSigma = k₁ ∧ D₁.2.2.junction = j₁ := by
  by_cases h : a = a'
  · subst h
    rw [legExchange, if_pos rfl, star_ne_zero] at hne
    cases a <;>
      obtain ⟨⟨u, w⟩, ⟨X, x, y⟩, ⟨X', x', y'⟩, h₁, h₂⟩ := exists_of_liftBlocks_ne_zero hne <;>
      obtain ⟨e, j, d, k, st⟩ := D <;>
      simp only [pairJunctions, Function.comp_apply, Prod.swap_prod_mk, StandJunction.toSigma,
        Tree.junction, Prod.mk.injEq] at h₁ h₂ <;>
      obtain ⟨h₂, h₂'⟩ := h₂ <;> cases h₂ <;> cases h₂' <;>
      obtain ⟨rfl, rfl⟩ := h₁
    · exact ⟨⟨X, x, _, y, st⟩, rfl, rfl, rfl⟩
    · exact ⟨⟨X, y, _, x, st⟩, rfl, rfl, rfl⟩
    · exact ⟨⟨X, y, _, x, st⟩, rfl, rfl, rfl⟩
  · rw [legExchange, if_neg h] at hne
    have e := (ite_ne_right_iff.1 hne).1
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e
    exact ⟨regroup (Ne.symm h) D, regroup_state _ D, (regroup_stand _ D).trans e.1.symm,
      (regroup_junction _ D).trans e.2.symm⟩

variable (B)

/-- The product of two matrices in the two orders on all states and junctions, from that on states
with two junctions. -/
theorem sum_matrix_mul_matrix_eq_legExchange {s t : M} {a z a' z' : Leg} (hz' : z' ≠ a)
    (hz : z ≠ a') (w : Walk (a, true) (z, true)) (w' : Walk (a', true) (z', true)) (σ σ' : Bool)
    (H : ∀ (F : Frame M) (D : Double T s t a' a F) (D' : Double T t s z z' F),
      pairMatrix B hz' w' w D D' = ∑ D₁ : Double T t s a a' F, ∑ D₁' : Double T s t z' z F,
        startCoeff B σ D D₁ * pairMatrix B hz w w' D₁ D₁' * startCoeff B σ' D₁' D')
    (y'' y j' j k' k : Σ a b c, T.V a b c) :
    ∑ y', w.matrix B s (y'', j') (y', j) * w'.matrix B t (y', k') (y, k) =
      ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁,
        (∑ y', w'.matrix B t (y'', k₁') (y', k₁) * w.matrix B s (y', j₁') (y, j₁)) *
          (legExchange B σ s t a a' (k₁, j₁) (j, k) *
            legExchange B σ' s t z z' (k', j') (j₁', k₁')) := by
  classical
  let J := Σ a b c, T.V a b c
  let f : J → J → J → J → ℂ := fun k₁' k₁ j₁' j₁ =>
    (∑ y', w'.matrix B t (y'', k₁') (y', k₁) * w.matrix B s (y', j₁') (y, j₁)) *
      (legExchange B σ s t a a' (k₁, j₁) (j, k) * legExchange B σ' s t z z' (k', j') (j₁', k₁'))
  have hsupp : ∀ k₁' k₁ j₁' j₁, f k₁' k₁ j₁' j₁ ≠ 0 → ∃ F, ∃ D : Double T s t a' a F,
      ∃ D' : Double T t s z z' F, ∃ D₁ : Double T t s a a' F, ∃ D₁' : Double T s t z' z F,
        (D.2.2.state = y ∧ D.2.2.junction = k ∧ D.2.1.toSigma = j ∧ D'.2.2.state = y'' ∧
          D'.2.2.junction = j' ∧ D'.2.1.toSigma = k') ∧
        D₁.2.2.state = y ∧ D₁.2.2.junction = j₁ ∧ D₁.2.1.toSigma = k₁ ∧ D₁'.2.2.state = y'' ∧
          D₁'.2.2.junction = k₁' ∧ D₁'.2.1.toSigma = j₁' := by
    intro k₁' k₁ j₁' j₁ hne
    obtain ⟨y', -, hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hne)
    obtain ⟨F, D₁, D₁', p₁, p₂, p₃, p₄, p₅, p₆⟩ := exists_doubles_of_matrix_ne_zero B hz w w' hy'
    have hG := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
    have hG' := right_ne_zero_of_mul (right_ne_zero_of_mul hne)
    subst p₁ p₂ p₃ p₄ p₅ p₆
    obtain ⟨D, d₁, d₂, d₃⟩ := exists_double_of_legExchange_left D₁ hG
    obtain ⟨D', d₁', d₂', d₃'⟩ := exists_double_of_legExchange_right D₁' hG'
    exact ⟨F, D, D', D₁, D₁', ⟨d₁, d₃, d₂, d₁', d₃', d₂'⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change _ = ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁, f k₁' k₁ j₁' j₁
  by_cases hex : ∃ F, ∃ D : Double T s t a' a F, ∃ D' : Double T t s z z' F,
      D.2.2.state = y ∧ D.2.2.junction = k ∧ D.2.1.toSigma = j ∧
        D'.2.2.state = y'' ∧ D'.2.2.junction = j' ∧ D'.2.1.toSigma = k'
  · obtain ⟨F, D, D', rfl, rfl, rfl, rfl, rfl, rfl⟩ := hex
    rw [← pairMatrix_eq_sum_matrix B hz' w' w D D', H]
    refine Eq.trans (Fintype.sum_prod_type' (f := fun (D₁ : Double T t s a a' F)
      (D₁' : Double T s t z' z F) => startCoeff B σ D D₁ * pairMatrix B hz w w' D₁ D₁' *
        startCoeff B σ' D₁' D')).symm ?_
    refine Eq.trans ?_ (show ∑ q : ((J × J) × J × J), f q.1.1 q.1.2 q.2.1 q.2.2 = _ by
      simp only [Fintype.sum_prod_type, J])
    have hne : ∀ p : Double T t s a a' F × Double T s t z' z F,
        startCoeff B σ D p.1 * pairMatrix B hz w w' p.1 p.2 * startCoeff B σ' p.2 D' ≠ 0 →
        p.1.2.2.state = D.2.2.state ∧ p.2.2.2.state = D'.2.2.state := fun p h =>
      ⟨(ite_ne_right_iff.1 (left_ne_zero_of_mul (left_ne_zero_of_mul h))).1,
        (ite_ne_right_iff.1 (right_ne_zero_of_mul h)).1.symm⟩
    have hval : ∀ p : Double T t s a a' F × Double T s t z' z F,
        p.1.2.2.state = D.2.2.state → p.2.2.2.state = D'.2.2.state →
        startCoeff B σ D p.1 * pairMatrix B hz w w' p.1 p.2 * startCoeff B σ' p.2 D' =
          f p.2.2.2.junction p.1.2.1.toSigma p.2.2.1.toSigma p.1.2.2.junction := by
      intro p e₁ e₂
      rw [startCoeff, if_pos e₁, startCoeff, if_pos e₂.symm, pairMatrix_eq_sum_matrix]
      simp only [f, e₁, e₂]
      ring
    refine Finset.sum_bij_ne_zero
      (fun p _ _ => ((p.2.2.2.junction, p.1.2.1.toSigma), p.2.2.1.toSigma, p.1.2.2.junction))
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p _ hp q _ hq e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext
        (double_ext ((hne p hp).1.trans (hne q hq).1.symm) e.2.2 e.1.2)
        (double_ext ((hne p hp).2.trans (hne q hq).2.symm) e.1.1 e.2.1)
    · rintro ⟨⟨k₁', k₁⟩, j₁', j₁⟩ _ hf
      obtain ⟨F₁, E, E', D₁, D₁', ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩, q₁, q₂, q₃, q₄, q₅, q₆⟩ :=
        hsupp _ _ _ _ hf
      obtain rfl : F₁ = F := funext fun l => by
        rw [frame_apply E l, frame_apply D l, r₁, r₂, r₃]
      subst q₂ q₃ q₅ q₆
      exact ⟨(D₁, D₁'), Finset.mem_univ _, by rw [hval _ q₁ q₄]; exact hf, rfl⟩
    · exact fun p _ hp => hval p (hne p hp).1 (hne p hp).2
  · refine (Finset.sum_eq_zero fun y' _ => ?_).trans (Finset.sum_eq_zero fun k₁' _ =>
      Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun j₁' _ =>
        Finset.sum_eq_zero fun j₁ _ => ?_).symm
    · by_contra hne
      exact hex (exists_doubles_of_matrix_ne_zero B hz' w' w hne)
    · by_contra hne
      obtain ⟨F, D, D', -, -, hh, -⟩ := hsupp _ _ _ _ hne
      exact hex ⟨F, D, D', hh⟩

/-- **Two strings on two visits at a splitting vertex exchange on the legs that they share.** -/
theorem sum_matrix_mul_matrix_eq_exchange {s t : M} {a z a' z' : Leg} {i iz i' iz' : ℕ}
    {o oz o' oz' : Bool} (v : Visit ⟨a, false, i⟩ ⟨z, false, iz⟩)
    (v' : Visit ⟨a', false, i'⟩ ⟨z', false, iz'⟩) (hv : v.EndSheets o oz)
    (hv' : v'.EndSheets o' oz') (hnc : ∀ c ∈ v.chords, ∀ c' ∈ v'.chords, c.NoCross c')
    (hz' : z' ≠ a) (hz : z ≠ a') (y'' y j' j k' k : Σ a b c, T.V a b c) :
    ∑ y', v.midWalk.matrix B s (y'', j') (y', j) * v'.midWalk.matrix B t (y', k') (y, k) =
      ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁,
        (∑ y', v'.midWalk.matrix B t (y'', k₁') (y', k₁) *
          v.midWalk.matrix B s (y', j₁') (y, j₁)) *
        ((if a = a' then Star.star (edgeExchange B
            (exchangeSense (decide (i < i')) (decide (a = .root)) o o') (decide (a = .root)) s t
            (k₁, j₁) (j, k))
          else if k₁ = k ∧ j₁ = j then 1 else 0) *
        (if z = z' then edgeExchange B
            (exchangeSense (!decide (iz < iz')) (decide (z ≠ .root)) oz oz')
            (decide (z ≠ .root)) s t (k₁', j₁') (j', k')
          else if k₁' = k' ∧ j₁' = j' then 1 else 0)) := by
  refine (sum_matrix_mul_matrix_eq_legExchange B hz' hz v.midWalk v'.midWalk _ _
    (fun F D D' => pairMatrix_eq_sum_exchange B v v' hv hv' hnc hz' hz D D')
    y'' y j' j k' k).trans ?_
  refine Finset.sum_congr rfl fun k₁' _ => Finset.sum_congr rfl fun k₁ _ =>
    Finset.sum_congr rfl fun j₁' _ => Finset.sum_congr rfl fun j₁ _ => ?_
  refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) ?_ ?_)
  · unfold legExchange
    simp only [Prod.swap_prod_mk, Prod.mk.injEq]
  · unfold legExchange
    simp only [Prod.swap_prod_mk, Prod.mk.injEq, edgeExchange_transpose B _ _ s t k' j' j₁' k₁',
      star_star, exchangeSense_not, decide_not, eq_comm]

/-- **Two strings exchange also where one starts on the leg on which the other ends**, the latter
read backwards. -/
theorem sum_matrix_mul_star_matrix_eq_exchange {s u : M} {a z a' z' : Leg} {i iz i' iz' : ℕ}
    {o oz o' oz' : Bool} (v : Visit ⟨a, false, i⟩ ⟨z, false, iz⟩)
    (v' : Visit ⟨a', false, i'⟩ ⟨z', false, iz'⟩) (hv : v.EndSheets o oz)
    (hv' : v'.EndSheets o' oz') (hnc : ∀ c ∈ v.chords, ∀ c' ∈ v'.chords, c.NoCross c')
    (ha : a' ≠ a) (hz : z ≠ z') (y'' y j' j r' r : Σ a b c, T.V a b c) :
    ∑ y', v.midWalk.matrix B s (y'', j') (y', j) *
        Star.star (v'.midWalk.matrix B u (y, r') (y', r)) =
      ∑ r₁', ∑ r₁, ∑ j₁', ∑ j₁,
        (∑ y', Star.star (v'.midWalk.matrix B u (y', r₁') (y'', r₁)) *
          v.midWalk.matrix B s (y', j₁') (y, j₁)) *
        ((if a = z' then Star.star (edgeExchange B
            (exchangeSense (decide (i < iz')) (decide (a = .root)) o oz') (decide (a = .root)) s u
            (r₁', j₁) (j, r'))
          else if r₁' = r' ∧ j₁ = j then 1 else 0) *
        (if z = a' then edgeExchange B
            (exchangeSense (!decide (iz < i')) (decide (z ≠ .root)) oz o')
            (decide (z ≠ .root)) s u (r₁, j₁') (j', r)
          else if r₁ = r ∧ j₁' = j' then 1 else 0)) := by
  obtain ⟨c, hc, hK⟩ := v'.exists_matrix_reverse B u
  have h := sum_matrix_mul_matrix_eq_exchange B (s := s) (t := u) v v'.reverse hv hv'.reverse
    (fun d hd d' hd' => by
      rw [Visit.chords_reverse, List.mem_reverse, List.mem_map] at hd'
      obtain ⟨e, he, rfl⟩ := hd'
      exact (hnc d hd e he).reverse) ha hz y'' y j' j r r'
  simp only [hK, mul_left_comm _ c, ← Finset.mul_sum, mul_assoc] at h
  rw [Finset.sum_comm]
  simpa only [mul_assoc] using mul_left_cancel₀ hc h

end SplittingVertex

end FusionTheory
