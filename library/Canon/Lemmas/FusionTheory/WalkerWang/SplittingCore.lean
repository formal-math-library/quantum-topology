/-
Two visits of parallel ends behind their fused end.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingFusingGauges
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingParallel

/-!
# Two ends on one visit behind their fused end

An end runs through a visit, then a second one after it. Behind the fused end this is the visit
of the fused end: where the two start side by side they are brought into the order of their copy,
they go as their product, and the monodromies make the twists of the two ends into the twist of
the fused one.

## Main results

* `FusionTheory.SplittingVertex.Visit.insMap_comp_visits`: the identity behind the fused end.
-/

open CategoryTheory MonoidalCategory BraidSlide

universe u

namespace CategoryTheory.BraidSlide

variable {C : Type*} [Category C] [MonoidalCategory C]

variable [BraidedCategory C]

/-- A move between configurations given by other names. -/
theorem moveSecond_comp_eqToHom (o : Bool) (S T : C) (l : List C) {p p' q q' : Slot} (hp : p = p')
    (hq : q = q') :
    (moveSecond o o S T l p q).hom ≫ eqToHom (congrArg (pairWord S T · l) hq) =
      eqToHom (congrArg (pairWord S T · l) hp) ≫ (moveSecond o o S T l p' q').hom := by
  subst hp hq
  simp

/-- A move of the first point between configurations given by other names. -/
theorem eqToHom_comp_moveFirst (o : Bool) (S T : C) (l : List C) {p p' q q' : Slot} (hp : p = p')
    (hq : q = q') :
    eqToHom (congrArg (pairWord S T · l) hp) ≫ (moveFirst o o S T l p' q').hom =
      (moveFirst o o S T l p q).hom ≫ eqToHom (congrArg (pairWord S T · l) hq) := by
  subst hp hq
  simp

/-- A move of the second point to where it is does nothing. -/
theorem moveSecond_eqToHom (o : Bool) (S T : C) (l : List C) {p q : Slot} (h : p = q) :
    (moveSecond o o S T l p q).hom = eqToHom (congrArg (pairWord S T · l) h) := by
  subst h
  simp [moveSecond]

omit [BraidedCategory C] in
/-- Exchanging the names in configurations given by other names. -/
theorem eqToHom_comp_swapPair (S T : C) (l : List C) {p p' r : Slot} (hp : p = p') (hr : p.swap = r) :
    eqToHom (congrArg (pairWord S T · l) hp) ≫ (swapPair S T p' l).hom ≫
        eqToHom (congrArg (pairWord T S · l) ((congrArg Slot.swap hp.symm).trans hr)) =
      (swapPair S T p l).hom ≫ eqToHom (congrArg (pairWord T S · l) hr) := by
  subst hp hr
  simp

/-- A move of the first point, seen with the names exchanged and given by other names. -/
theorem moveFirst_swap_congr (o : Bool) (S T : C) (l : List C) {p q p' q' : Slot}
    (hp : p.swap = p') (hq : q.swap = q') :
    (moveFirst o o S T l p q).hom ≫ (swapPair S T q l).hom ≫
        eqToHom (congrArg (pairWord T S · l) hq) =
      (swapPair S T p l).hom ≫ eqToHom (congrArg (pairWord T S · l) hp) ≫
        (moveSecond o o T S l p' q').hom := by
  subst hp hq
  simp [moveFirst_swap]

end CategoryTheory.BraidSlide

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

namespace SplittingVertex

/-- Two ends at different ranks, named the other way round. -/
theorem swap_conf {x y : Stop} (h : x.rank ≠ y.rank) : (conf x y).swap = conf y x := by
  rw [conf, conf, swap_gapSlot, ← decide_not]
  refine congrArg _ (decide_eq_decide.2 ?_)
  rw [not_le]
  exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle h.symm⟩

/-- The end moving beside a standing one, as the second end in the order of ranks. -/
theorem Visit.besideHom_eq_secondHom (s t : M) (d : Leg) (F : Frame M) (w : Stop) :
    ∀ {x z : Stop} (v : Visit x z) (hx : standSlot d (gap x.pos) = conf w x)
      (hz : standSlot d (gap z.pos) = conf w z),
      (∀ c ∈ v.chords, standSlot d (gap c.tgt.pos) = conf w c.tgt) →
      (v.besideHom B s t d F).hom ≫ eqToHom (congrArg (standWord T s t F) hz) =
        eqToHom (congrArg (standWord T s t F) hx) ≫
          (v.secondHom B (simpleObj T s) (simpleObj T t) (F .fst) (F .snd) w).hom
  | _, _, .nil _, _, _, _ => by simp [Visit.besideHom, Visit.secondHom]
  | _, _, .cons c v, hx, hz, h => by
    let _ := B.braidedCategory
    have hy := h c (List.mem_cons_self ..)
    simp only [Visit.besideHom, Visit.secondHom, Iso.trans_hom, Category.assoc]
    rw [v.besideHom_eq_secondHom s t d F w hy hz fun e he => h e (List.mem_cons_of_mem _ he),
      reassoc_of% moveSecond_comp_eqToHom c.over (simpleObj T s) (simpleObj T t)
        [simpleObj T (F .fst), simpleObj T (F .snd)] hx hy]

/-- A visit that never leaves its end is empty. -/
theorem Visit.hom_of_src_ne (s t : M) (d : Leg) (F : Frame M) :
    ∀ {x z : Stop} (v : Visit x z) (h : x = z), (∀ k ∈ v.chords, k.src ≠ z) →
      (v.besideHom B t s d F).hom =
          eqToHom (congrArg (fun y : Stop => standWord T t s F (standSlot d (gap y.pos))) h) ∧
        (v.firstHom B (simpleObj T s) (simpleObj T t) (F .fst) (F .snd) z).hom =
          eqToHom (congrArg (fun y : Stop => pairWord (simpleObj T s) (simpleObj T t) (conf y z)
            [simpleObj T (F .fst), simpleObj T (F .snd)]) h)
  | _, _, .nil _, _, _ => by simp [Visit.besideHom, Visit.firstHom]
  | _, _, .cons c _, h, hs => absurd h (hs c (List.mem_cons_self ..))

/-- What holds at every start of a chord holds at the start of a visit. -/
theorem Visit.swap_conf_src (f : Stop → Slot) (d : Leg) :
    ∀ {x z : Stop} (v : Visit x z), x ≠ z →
      (∀ k ∈ v.chords, (f k.src).swap = standSlot d (gap k.src.pos) ∧ k.src ≠ z) →
        (f x).swap = standSlot d (gap x.pos)
  | _, _, .nil _, h, _ => absurd rfl h
  | _, _, .cons c _, _, hs => (hs c (List.mem_cons_self ..)).1

/-- The last end moving beside a standing one, as the first end in the order of ranks, brought to
its place at the end. -/
theorem Visit.swapPair_comp_besideHom_firstHom (s t : M) (d : Leg) (F : Frame M) (h : Bool)
    (q : Slot) :
    letI := B.braidedCategory
    ∀ {x z : Stop} (v : Visit x z) (hq : q.swap = standSlot d (gap z.pos))
      (hx : (conf x z).swap = standSlot d (gap x.pos)), x ≠ z →
      (∀ c ∈ v.chords, (conf c.src z).swap = standSlot d (gap c.src.pos) ∧ c.src ≠ z) →
      (∀ c ∈ v.chords, c.tgt = z → c.over = h) →
      (swapPair (simpleObj T s) (simpleObj T t) (conf x z)
          [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
          eqToHom (congrArg (standWord T t s F) hx) ≫ (v.besideHom B t s d F).hom =
        (v.firstHom B (simpleObj T s) (simpleObj T t) (F .fst) (F .snd) z).hom ≫
          (moveFirst h h (simpleObj T s) (simpleObj T t)
            [simpleObj T (F .fst), simpleObj T (F .snd)] (conf z z) q).hom ≫
          (swapPair (simpleObj T s) (simpleObj T t) q
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
          eqToHom (congrArg (standWord T t s F) hq)
  | _, _, .nil _, _, _, hne, _, _ => absurd rfl hne
  | _, z, .cons c v, hq, hx, _, hs, ho => by
    let _ := B.braidedCategory
    simp only [Visit.besideHom, Visit.firstHom, Iso.trans_hom, Category.assoc]
    have hs' : ∀ k ∈ v.chords, (conf k.src z).swap = standSlot d (gap k.src.pos) ∧ k.src ≠ z :=
      fun k hk => hs k (List.mem_cons_of_mem _ hk)
    by_cases hy : c.tgt = z
    · obtain rfl : c.over = h := ho c (List.mem_cons_self ..) hy
      have hnil := v.hom_of_src_ne B s t d F hy fun k hk => (hs' k hk).2
      subst hy
      rw [hnil.1, hnil.2]
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      rw [← moveFirst_swap_congr c.over (simpleObj T s) (simpleObj T t)
        [simpleObj T (F .fst), simpleObj T (F .snd)] hx hq, ← moveFirst_trans (q := conf c.tgt c.tgt),
        Iso.trans_hom, Category.assoc]
    · have he := v.swap_conf_src (conf · z) d hy hs'
      rw [← reassoc_of% moveFirst_swap_congr c.over (simpleObj T s) (simpleObj T t)
        [simpleObj T (F .fst), simpleObj T (F .snd)] hx he,
        v.swapPair_comp_besideHom_firstHom s t d F h q hq he hy hs'
          fun k hk => ho k (List.mem_cons_of_mem _ hk)]

/-- Morphisms of a point in a word are linear in the point. -/
theorem insMap_smul (r : ℂ) {S S' : T.Obj} (g : S ⟶ S') :
    ∀ (l : List T.Obj) (i : ℕ), insMap (r • g) l i = r • insMap g l i
  | [], _ => MonoidalLinear.smul_whiskerRight _ _ _
  | _ :: _, 0 => MonoidalLinear.smul_whiskerRight _ _ _
  | X :: l, i + 1 =>
    (congrArg (X ◁ ·) (insMap_smul r g l i)).trans (MonoidalLinear.whiskerLeft_smul _ _ _)

/-- Monodromies in the two senses are inverse scalars. -/
theorem monodromy_not_mul (o : Bool) (t s w : M) :
    B.monodromy (!o) t s w * B.monodromy o t s w = 1 := by
  have ht := turnPhase_mul_star B o t
  have hs := turnPhase_mul_star B o s
  have hw := turnPhase_mul_star B o w
  have h : ∀ p, B.monodromy p t s w =
      turnPhase B p w / (turnPhase B p t * turnPhase B p s) := fun p => by
    cases p <;> simp [Braiding.monodromy, turnPhase]
  have hn : ∀ x, turnPhase B (!o) x = star (turnPhase B o x) := fun x => by
    cases o <;> simp [turnPhase]
  rw [h, h, hn, hn, hn, div_mul_div_comm, mul_comm (star _) (turnPhase B o w), hw,
    show star (turnPhase B o t) * star (turnPhase B o s) * (turnPhase B o t * turnPhase B o s) =
      turnPhase B o t * star (turnPhase B o t) * (turnPhase B o s * star (turnPhase B o s)) by ring,
    ht, hs]
  simp

/-- The monodromy of a chord that does not start on the middle of the root is that of its turns. -/
theorem Chord.monodromy_turns (c : Chord) (t s w : M) (h : ¬(c.src.leg = .root ∧ c.src.corner = false)) :
    (bif (conf c.src c.tgt).secondBefore then 1 else B.monodromy c.over t s w) =
      B.monodromy c.over t s w ^ c.turns := by
  rw [secondBefore_conf, Chord.turns]
  by_cases hle : c.src.rank ≤ c.tgt.rank
  · rw [decide_eq_true hle, if_neg fun hh => absurd hh.1 (not_lt.2 hle)]
    simp
  · rw [decide_eq_false hle, if_pos ⟨not_le.1 hle, h⟩]
    simp

/-- A chord from the middle of the root to a corner or to another leg passes the middle of the
root. -/
theorem Stop.rank_lt_root {x y : Stop} (hx : x.leg = .root) (hx' : x.corner = false)
    (hy : y.corner = true ∨ y.leg ≠ .root) : y.rank < x.rank := by
  obtain ⟨l, k, i⟩ := x
  obtain ⟨l', k', i'⟩ := y
  subst hx hx'
  cases l' <;> cases k' <;> simp_all [Stop.rank, Stop.side, Prod.Lex.toLex_lt_toLex]

/-- The twists of two ends along a visit, times what they collect, make the twist of their
channel. -/
theorem Visit.phase_mul_monodromy (h : Bool) (t s w : M) {xa xz : Stop} (v : Visit xa xz)
    (hne : xa ≠ xz) (hxa : xa.corner = false) (hza : xz.leg ≠ xa.leg)
    (hcross : v.chords.Pairwise Chord.NoCross)
    (hends : ∀ c ∈ v.chords, (c.src.corner = true ∨ c.src = xa) ∧ (c.tgt.corner = true ∨ c.tgt = xz))
    (hfirst : ∀ c ∈ v.chords, c.src = xa → c.over = h) :
    v.walk.phase B t * v.walk.phase B s * ((bif decide (xa.leg = .root) then
        B.monodromy (!h) t s w else 1) * (v.chords.map fun c =>
          bif (conf c.src c.tgt).secondBefore then 1 else B.monodromy c.over t s w).prod) =
      v.walk.phase B w := by
  have key : (bif decide (xa.leg = .root) then B.monodromy (!h) t s w else 1) * (v.chords.map fun c =>
      bif (conf c.src c.tgt).secondBefore then 1 else B.monodromy c.over t s w).prod =
      (v.chords.map fun c => B.monodromy c.over t s w ^ c.turns).prod := by
    cases v with
    | nil => exact absurd rfl hne
    | cons c v =>
      rw [Visit.chords] at hends hfirst hcross ⊢
      rw [List.pairwise_cons] at hcross
      have hh : c.over = h := hfirst c (List.mem_cons_self ..) rfl
      have htail : ∀ d ∈ v.chords, ¬(d.src.leg = .root ∧ d.src.corner = false) := by
        rintro d hd ⟨-, hd'⟩
        rcases (hends d (List.mem_cons_of_mem _ hd)).1 with h1 | h1
        · simp [hd'] at h1
        · have hov : c.over = d.over := by rw [hh, hfirst d (List.mem_cons_of_mem _ hd) h1]
          exact (hcross.1 d hd hov).1.1 (congrArg Stop.rank h1.symm)
      simp only [List.map_cons, List.prod_cons]
      rw [List.map_congr_left fun d hd => d.monodromy_turns B t s w (htail d hd), ← mul_assoc]
      refine congrArg (· * _) ?_
      by_cases hr : c.src.leg = .root
      · have hy : c.tgt.corner = true ∨ c.tgt.leg ≠ .root :=
          (hends c (List.mem_cons_self ..)).2.imp_right fun e => by rw [e, ← hr]; exact hza
        have hlt := Stop.rank_lt_root hr hxa hy
        rw [decide_eq_true hr, secondBefore_conf, decide_eq_false (not_le.2 hlt), Chord.turns,
          if_neg fun hh => hh.2 ⟨hr, hxa⟩, pow_zero, hh]
        exact monodromy_not_mul B h t s w
      · rw [decide_eq_false hr, cond_false, one_mul]
        exact c.monodromy_turns B t s w fun hh => hr hh.1
  rw [key, v.walk_phase, v.walk_phase, v.walk_phase, ← List.prod_map_mul, ← List.prod_map_mul]
  refine congrArg List.prod (List.map_congr_left fun c _ => ?_)
  rw [← mul_pow, ← mul_pow, turnPhase_mul_monodromy]

/-- The two adjacent ends that a fused end splits into, the second on the left. -/
noncomputable def splitPair (s t : M) (F : Frame M) (g : ℕ) :
    insWord (simpleObj T t ⊗ simpleObj T s) [simpleObj T (F .fst), simpleObj T (F .snd)] g ≅
      pairWord (simpleObj T s) (simpleObj T t) (adjSlot true g)
        [simpleObj T (F .fst), simpleObj T (F .snd)] :=
  blockSplit (simpleObj T t) (simpleObj T s) g _ ≪≫ swapAdj (simpleObj T s) (simpleObj T t) g _

/-- **Two visits one after the other behind a fused end are the visit of the fused end**, between
any expansions that differ from the two adjacent ends by bringing them into the order of their
copy. -/
theorem Visit.insMap_comp_visits (h h' : Bool) {s t w : M} (al : T.V t s w) (F : Frame M)
    {xa xz : Stop} (v : Visit xa xz) (hxa : xa.corner = false) (hxz : xz.corner = false)
    (hza : xz.leg ≠ xa.leg) (hcross : v.chords.Pairwise Chord.NoCross)
    (hends : ∀ c ∈ v.chords, (c.src.corner = true ∨ c.src = xa) ∧ (c.tgt.corner = true ∨ c.tgt = xz))
    (hfirst : ∀ c ∈ v.chords, c.src = xa → c.over = h)
    (hlast : ∀ c ∈ v.chords, c.tgt = xz → c.over = h')
    (R : standWord T s t F (standSlot xa.leg (gap xz.pos)) ≅
      standWord T t s F (standSlot xz.leg (gap xa.pos)))
    (hz' : (standSlot xa.leg (gap xz.pos)).swap = standSlot xz.leg (gap xa.pos))
    (hR : R.hom = (swapPair (simpleObj T s) (simpleObj T t) (standSlot xa.leg (gap xz.pos))
      [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
        eqToHom (congrArg (standWord T t s F) hz'))
    (ψ : insWord (simpleObj T t ⊗ simpleObj T s) [simpleObj T (F .fst), simpleObj T (F .snd)]
      (gap xa.pos) ⟶ standWord T s t F (standSlot xa.leg (gap xa.pos)))
    (ψ' : insWord (simpleObj T t ⊗ simpleObj T s) [simpleObj T (F .fst), simpleObj T (F .snd)]
      (gap xz.pos) ⟶ standWord T t s F (standSlot xz.leg (gap xz.pos)))
    (hA : letI := B.braidedCategory
      insMap (splitting al) _ (gap xa.pos) ≫ ψ ≫ (moveSecond h h (simpleObj T s) (simpleObj T t)
          [simpleObj T (F .fst), simpleObj T (F .snd)] (standSlot xa.leg (gap xa.pos))
          (conf xa xa)).hom =
        (bif decide (xa.leg = .root) then B.monodromy (!h) t s w else 1) •
          (insMap (splitting al) _ (gap xa.pos) ≫ (splitPair s t F (gap xa.pos)).hom ≫
            eqToHom (congrArg (standWord T s t F) (adjSlot_eq_conf xa))))
    (hB : letI := B.braidedCategory
      (splitPair s t F (gap xz.pos)).hom ≫
          eqToHom (congrArg (standWord T s t F) (adjSlot_eq_conf xz)) ≫
          (moveFirst h' h' (simpleObj T s) (simpleObj T t)
            [simpleObj T (F .fst), simpleObj T (F .snd)] (conf xz xz)
            (standSlot xz.leg (gap xz.pos)).swap).hom ≫
          (swapPair (simpleObj T s) (simpleObj T t) (standSlot xz.leg (gap xz.pos)).swap
            [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
          eqToHom (congrArg (standWord T t s F) (BraidSlide.swap_swap _)) = ψ') :
    (v.walk.phase B t * v.walk.phase B s) • (insMap (splitting al) _ (gap xa.pos) ≫ ψ ≫
        (v.besideHom B s t xa.leg F).hom ≫ R.hom ≫ (v.besideHom B t s xz.leg F).hom) =
      v.walk.phase B w • ((v.hom B (simpleObj T w) (F .fst) (F .snd)).hom ≫
        insMap (splitting al) _ (gap xz.pos) ≫ ψ') := by
  let _ := B.braidedCategory
  have hne : xa ≠ xz := fun e => hza (congrArg Stop.leg e).symm
  have hnr : xa.rank ≠ xz.rank := Stop.rank_injective.ne hne
  have hz : standSlot xa.leg (gap xz.pos) = conf xa xz := standSlot_eq_conf hxa (Or.inr hza)
  have hx' : (conf xa xz).swap = standSlot xz.leg (gap xa.pos) := by rw [← hz, hz']
  have htgt : ∀ c ∈ v.chords, standSlot xa.leg (gap c.tgt.pos) = conf xa c.tgt := fun c hc =>
    standSlot_eq_conf hxa ((hends c hc).2.imp_right fun e => by rw [e]; exact hza)
  have hsrc : ∀ c ∈ v.chords, (conf c.src xz).swap = standSlot xz.leg (gap c.src.pos) ∧
      c.src ≠ xz := fun c hc => by
    have hd : c.src ≠ xz := fun e => by
      rcases (hends c hc).1 with h1 | h1
      · simp [e, hxz] at h1
      · exact hne (h1.symm.trans e)
    refine ⟨?_, hd⟩
    rw [swap_conf (Stop.rank_injective.ne hd), standSlot_eq_conf hxz
      ((hends c hc).1.imp_right fun e => by rw [e]; exact hza.symm)]
  have hpost := v.swapPair_comp_besideHom_firstHom B s t xz.leg F h'
    (standSlot xz.leg (gap xz.pos)).swap (BraidSlide.swap_swap _) hx' hne hsrc hlast
  have hR' : R.hom = eqToHom (congrArg (standWord T s t F) hz) ≫
      (swapPair (simpleObj T s) (simpleObj T t) (conf xa xz)
        [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
      eqToHom (congrArg (standWord T t s F) hx') :=
    hR.trans (eqToHom_comp_swapPair (simpleObj T s) (simpleObj T t) _ hz hz').symm
  have hpre : (v.besideHom B s t xa.leg F).hom ≫ eqToHom (congrArg (standWord T s t F) hz) =
      (moveSecond h h (simpleObj T s) (simpleObj T t)
        [simpleObj T (F .fst), simpleObj T (F .snd)] (standSlot xa.leg (gap xa.pos))
        (conf xa xa)).hom ≫
      (v.secondHom B (simpleObj T s) (simpleObj T t) (F .fst) (F .snd) xa).hom := by
    cases v with
    | nil => exact absurd rfl hne
    | cons c v =>
      obtain rfl : c.over = h := hfirst c (List.mem_cons_self ..) rfl
      have hy := htgt c (List.mem_cons_self ..)
      simp only [Visit.besideHom, Visit.secondHom, Iso.trans_hom, Category.assoc]
      rw [v.besideHom_eq_secondHom B s t c.src.leg F c.src hy hz
          fun e he => htgt e (List.mem_cons_of_mem _ he),
        reassoc_of% moveSecond_comp_eqToHom c.over (simpleObj T s) (simpleObj T t)
          [simpleObj T (F .fst), simpleObj T (F .snd)] rfl hy,
        eqToHom_refl, Category.id_comp, ← moveSecond_trans (q := conf c.src c.src), Iso.trans_hom,
        Category.assoc]
  have hsplit : ∀ g, (splitPair s t F g).hom =
      insMap (crossing true (simpleObj T s) (simpleObj T t)).inv
          [simpleObj T (F .fst), simpleObj T (F .snd)] g ≫
        (blockIso true (simpleObj T s) (simpleObj T t)
          [simpleObj T (F .fst), simpleObj T (F .snd)] true g).hom := fun g => by
    rw [splitPair, Iso.trans_hom, blockIso_true_eq]
  rw [hR']
  simp only [Category.assoc]
  rw [hpost, reassoc_of% hpre, reassoc_of% hA, ← hB, hsplit, hsplit]
  simp only [Linear.smul_comp, Category.assoc, insMap_comp_assoc, smul_smul]
  rw [reassoc_of% v.blockIso_comp_parallel B true (simpleObj T s) (simpleObj T t) (F .fst) (F .snd)
      hcross, reassoc_of% v.insMap_comp_hom B, insMap_comp_assoc, Category.assoc (splitting al),
    v.splitting_comp_parallelTwist B true al, insMap_smul, Linear.smul_comp, Linear.comp_smul,
    smul_smul, mul_assoc _ (cond _ _ _), v.phase_mul_monodromy B h t s w hne hxa hza hcross hends
      hfirst]

/-- At the root a fused end starts as the adjacent ends turned back by a monodromy. -/
theorem fusingStart_comp_root (h : Bool) {s t w : M} (al : T.V t s w) (F : Frame M) (i : ℕ) :
    letI := B.braidedCategory
    insMap (splitting al) _ 0 ≫ (fusingStart B h s t F .root).hom ≫
        (moveSecond h h (simpleObj T s) (simpleObj T t) [simpleObj T (F .fst), simpleObj T (F .snd)]
          (standSlot .root 0) (conf ⟨.root, false, i⟩ ⟨.root, false, i⟩)).hom =
      B.monodromy (!h) t s w • (insMap (splitting al) _ 0 ≫ (splitPair s t F 0).hom ≫
        eqToHom (congrArg (standWord T s t F) (adjSlot_eq_conf ⟨.root, false, i⟩))) := by
  let _ := B.braidedCategory
  have hq : adjSlot true 0 = conf (⟨.root, false, i⟩ : Stop) ⟨.root, false, i⟩ :=
    adjSlot_eq_conf ⟨.root, false, i⟩
  have hm := moveSecond_comp_eqToHom h (simpleObj T s) (simpleObj T t)
    [simpleObj T (F .fst), simpleObj T (F .snd)] (rfl : standSlot .root 0 = _) hq
  rw [eqToHom_refl, Category.id_comp] at hm
  have hb := blockIso_moveSecond h (simpleObj T s) (simpleObj T t)
    [simpleObj T (F .fst), simpleObj T (F .snd)] false true 0
  simp only [blockIso, insMapIso, Iso.trans_hom] at hb
  have hmu : (crossing (!h) (simpleObj T t) (simpleObj T s)).hom ≫
      (linkTwist h (simpleObj T s) (simpleObj T t) false true).hom ≫
        (crossing h (simpleObj T s) (simpleObj T t)).hom =
      (BraidSlide.monodromy (!h) (simpleObj T t) (simpleObj T s)).hom := by
    cases h <;> simp [BraidSlide.monodromy, linkTwist, crossing]
  rw [← hm]
  change insMap (splitting al) [simpleObj T (F .fst), simpleObj T (F .snd)] 0 ≫
    (insMap (crossing (!h) (simpleObj T t) (simpleObj T s)).hom _ 0 ≫ (blockSplit _ _ 0 _).hom) ≫
      (moveSecond h h (simpleObj T s) (simpleObj T t) _ (adjSlot false 0) (adjSlot true 0)).hom ≫
        _ = _
  simp only [Category.assoc]
  rw [reassoc_of% hb, insMap_comp_assoc, insMap_comp_assoc, insMap_comp_assoc, Category.assoc,
    Category.assoc, hmu, splitting_comp_monodromy, insMap_smul, Linear.smul_comp]
  simp only [splitPair, Iso.trans_hom, Category.assoc]

/-- On the first and the second leg a fused end starts as the adjacent ends. -/
theorem moveSecond_standSlot_self (o : Bool) (s t : M) (F : Frame M) {x : Stop}
    (hx : x.corner = false) (hd : x.leg ≠ .root) :
    letI := B.braidedCategory
    (moveSecond o o (simpleObj T s) (simpleObj T t) [simpleObj T (F .fst), simpleObj T (F .snd)]
        (standSlot x.leg (gap x.pos)) (conf x x)).hom =
      eqToHom (congrArg (standWord T s t F) (standSlot_eq_conf_self hx hd)) := by
  let _ := B.braidedCategory
  exact moveSecond_eqToHom o _ _ _ (standSlot_eq_conf_self hx hd)

/-- At the root a fused end ends as the adjacent ends. -/
theorem comp_fusingEnd_root (h : Bool) (s t : M) (F : Frame M) (i : ℕ) :
    letI := B.braidedCategory
    (splitPair s t F 0).hom ≫
        eqToHom (congrArg (standWord T s t F) (adjSlot_eq_conf ⟨.root, false, i⟩)) ≫
        (moveFirst h h (simpleObj T s) (simpleObj T t) [simpleObj T (F .fst), simpleObj T (F .snd)]
          (conf ⟨.root, false, i⟩ ⟨.root, false, i⟩) (standSlot .root 0).swap).hom ≫
        (swapPair (simpleObj T s) (simpleObj T t) (standSlot .root 0).swap
          [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
        eqToHom (congrArg (standWord T t s F) (BraidSlide.swap_swap _)) =
      (fusingEnd B h s t F .root).hom := by
  let _ := B.braidedCategory
  have hq : adjSlot true 0 = conf (⟨.root, false, i⟩ : Stop) ⟨.root, false, i⟩ :=
    adjSlot_eq_conf ⟨.root, false, i⟩
  have hm := eqToHom_comp_moveFirst h (simpleObj T s) (simpleObj T t)
    [simpleObj T (F .fst), simpleObj T (F .snd)] hq
    (rfl : (standSlot .root 0).swap = _)
  rw [eqToHom_refl, Category.comp_id] at hm
  rw [reassoc_of% hm]
  dsimp [splitPair, fusingEnd, standSlot, swapPair, swapAdj, adjSlot, gap, Stop.pos]
  simp [moveFirst]

/-- On the first leg a fused end ends as the adjacent ends, crossed. -/
theorem comp_fusingEnd_fst (h : Bool) (s t : M) (F : Frame M) (i : ℕ) :
    letI := B.braidedCategory
    (splitPair s t F 0).hom ≫
        eqToHom (congrArg (standWord T s t F) (adjSlot_eq_conf ⟨.fst, false, i⟩)) ≫
        (moveFirst h h (simpleObj T s) (simpleObj T t) [simpleObj T (F .fst), simpleObj T (F .snd)]
          (conf ⟨.fst, false, i⟩ ⟨.fst, false, i⟩) (standSlot .fst 0).swap).hom ≫
        (swapPair (simpleObj T s) (simpleObj T t) (standSlot .fst 0).swap
          [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
        eqToHom (congrArg (standWord T t s F) (BraidSlide.swap_swap _)) =
      (fusingEnd B h s t F .fst).hom := by
  let _ := B.braidedCategory
  have hp : adjSlot true 0 = conf (⟨.fst, false, i⟩ : Stop) ⟨.fst, false, i⟩ :=
    adjSlot_eq_conf ⟨.fst, false, i⟩
  have hm := eqToHom_comp_moveFirst h (simpleObj T s) (simpleObj T t)
    [simpleObj T (F .fst), simpleObj T (F .snd)] hp (rfl : (standSlot .fst 0).swap = _)
  rw [eqToHom_refl, Category.comp_id] at hm
  have hb := blockIso_moveFirst h (simpleObj T s) (simpleObj T t)
    [simpleObj T (F .fst), simpleObj T (F .snd)] true false 0
  rw [reassoc_of% hm, splitPair, Iso.trans_hom, blockIso_true_eq h, Category.assoc]
  erw [reassoc_of% hb]
  cases h <;> simp [fusingEnd, insMapIso, crossing, blockIso, swapPair, swapAdj] <;>
    exact congrArg (_ ≫ ·) (Category.comp_id _).symm

/-- On the second leg a fused end ends as the adjacent ends, crossed. -/
theorem comp_fusingEnd_snd (h : Bool) (s t : M) (F : Frame M) (i : ℕ) :
    letI := B.braidedCategory
    (splitPair s t F 1).hom ≫
        eqToHom (congrArg (standWord T s t F) (adjSlot_eq_conf ⟨.snd, false, i⟩)) ≫
        (moveFirst h h (simpleObj T s) (simpleObj T t) [simpleObj T (F .fst), simpleObj T (F .snd)]
          (conf ⟨.snd, false, i⟩ ⟨.snd, false, i⟩) (standSlot .snd 1).swap).hom ≫
        (swapPair (simpleObj T s) (simpleObj T t) (standSlot .snd 1).swap
          [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
        eqToHom (congrArg (standWord T t s F) (BraidSlide.swap_swap _)) =
      (fusingEnd B h s t F .snd).hom := by
  let _ := B.braidedCategory
  have hp : adjSlot true 1 = conf (⟨.snd, false, i⟩ : Stop) ⟨.snd, false, i⟩ :=
    adjSlot_eq_conf ⟨.snd, false, i⟩
  have hm := eqToHom_comp_moveFirst h (simpleObj T s) (simpleObj T t)
    [simpleObj T (F .fst), simpleObj T (F .snd)] hp (rfl : (standSlot .snd 1).swap = _)
  rw [eqToHom_refl, Category.comp_id] at hm
  have hb := blockIso_moveFirst h (simpleObj T s) (simpleObj T t)
    [simpleObj T (F .fst), simpleObj T (F .snd)] true false 1
  rw [reassoc_of% hm, splitPair, Iso.trans_hom, blockIso_true_eq h, Category.assoc]
  erw [reassoc_of% hb]
  cases h <;> simp [fusingEnd, insMapIso, crossing, blockIso, swapPair, swapAdj] <;>
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) rfl)

end SplittingVertex

end FusionTheory
