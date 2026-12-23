/-
The maps of the Reidemeister moves in Khovanov homology commute with isotopies.
-/
import Canon.Lemmas.Khovanov.EdgeMap
import Canon.Lemmas.Khovanov.Kink
import Canon.Lemmas.Khovanov.SpectrumRelabel
import Canon.Lemmas.Links3.Khovanov.IsotopyComposition
import Canon.Lemmas.Links3.Khovanov.IsotopySmoothing
import Canon.Published3.Khovanov.MoveMap

/-!
# The maps of the Reidemeister moves commute with isotopies

Khovanov's maps of the three Reidemeister moves are defined for diagrams in which the crossings of
the move have definite places.  Isotopies of the diagrams that carry one such place to another carry
the maps along.

## Main results

* `Published3.Khovanov.curlMap_isotopyMap`, `Published3.Khovanov.exists_bigonMap_isotopyMap`,
  `Published3.Khovanov.triangleMap_isotopyMap_iff`: the three moves.
-/

namespace KhovanovB.CubeRelabel

open Diagram.PD

/-- Leaving out a crossing keeps the order of the others. -/
theorem skip_lt_skip_iff {n : ℕ} (c : Fin n) {i j : Fin (n - 1)} : skip c i < skip c j ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def, skip_val, skip_val]
  split_ifs <;> omega

/-- The sign of a state does not change when a crossing with the `0`-smoothing is left out. -/
theorem reorderSign_skipEquiv {n m : ℕ} (π : Fin n ≃ Fin m) (c : Fin n) (s : Fin n → Bool) :
    reorderSign (skipEquiv π c) (fun k => s (skip c k)) =
      reorderSign π (Function.update s c false) := by
  have hs : ∀ k, Function.update s c false (skip c k) = s (skip c k) := fun k =>
    Function.update_of_ne (skip_ne c k) _ _
  refine congrArg ((-1 : ℤ) ^ ·) (Finset.card_bij (fun p _ => (skip c p.1, skip c p.2))
    (fun p hp => ?_) (fun p _ q _ h => Prod.ext (skip_injective c (congrArg Prod.fst h :))
      (skip_injective c (congrArg Prod.snd h :))) fun q hq => ?_)
  · rw [Finset.mem_filter, ← skip_lt_skip_iff c, ← skip_lt_skip_iff (π c), skip_skipEquiv,
      skip_skipEquiv] at hp
    rw [Finset.mem_filter, hs, hs]
    exact ⟨Finset.mem_univ _, hp.2⟩
  · have hne : ∀ k, Function.update s c false k = true → k ≠ c ∧ s k = true := fun k hk => by
      rcases eq_or_ne k c with rfl | hkc
      · exact (Bool.false_ne_true ((Function.update_self k false s).symm.trans hk)).elim
      · exact ⟨hkc, (Function.update_of_ne hkc _ _).symm.trans hk⟩
    obtain ⟨-, hlt, h₁, h₂, hgt⟩ := Finset.mem_filter.1 hq
    have e₁ := skip_unskip c q.1 (hne _ h₁).1
    have e₂ := skip_unskip c q.2 (hne _ h₂).1
    refine ⟨(unskip c q.1 (hne _ h₁).1, unskip c q.2 (hne _ h₂).1), ?_, Prod.ext e₁ e₂⟩
    rw [Finset.mem_filter, ← skip_lt_skip_iff c, ← skip_lt_skip_iff (π c), skip_skipEquiv,
      skip_skipEquiv]
    simp only [e₁, e₂]
    exact ⟨Finset.mem_univ _, hlt, (hne _ h₁).2, (hne _ h₂).2, hgt⟩

/-- The smoothing of the first crossing does not matter for the sign of a state if this crossing
stays the first one. -/
theorem reorderSign_update_first {n m : ℕ} {π : Fin n ≃ Fin m} {c : Fin n} (hc : (c : ℕ) = 0)
    (hπ : (π c : ℕ) = 0) (s : Fin n → Bool) (v : Bool) :
    reorderSign π (Function.update s c v) = reorderSign π s := by
  refine congrArg (fun F : Finset (Fin n × Fin n) => (-1 : ℤ) ^ F.card)
    (Finset.filter_congr fun p _ => ?_)
  by_cases h₁ : p.1 = c
  · refine iff_of_false (fun h => ?_) fun h => ?_ <;>
      exact Nat.not_lt_zero _ (hπ ▸ h₁ ▸ Fin.lt_def.1 h.2.2.2)
  by_cases h₂ : p.2 = c
  · refine iff_of_false (fun h => ?_) fun h => ?_ <;>
      exact Nat.not_lt_zero _ (hc ▸ h₂ ▸ Fin.lt_def.1 h.1)
  rw [Function.update_of_ne h₁, Function.update_of_ne h₂]

end KhovanovB.CubeRelabel

namespace Published3.Khovanov.CodeIsotopy

open Diagram Diagram.PD KhovanovB CubeRelabel

variable {R : Type*} [CommRing R] {D D' : PD} (φ : CodeIsotopy D D')

theorem state_carry_apply (S : EnhancedState D) (c : D.Crossing) :
    (φ.carry S).state (φ.crossing c) = S.state c :=
  (φ.carries_carry S).1 c

/-- An isotopy that carries the directions of the strands keeps the homological degree. -/
theorem homologicalDegree_carry {o : D.Orientation} {o' : D'.Orientation}
    (ho : ∀ c i, o'.out (φ.crossing c, i + φ.turn c) = o.out (c, i)) (S : EnhancedState D) :
    (φ.carry S).homologicalDegree o' = S.homologicalDegree o := by
  refine congrArg₂ (· - ·) (congrArg Nat.cast ?_)
    (congrArg Nat.cast (φ.isIsoVia.card_filter_sign_eq ho (-1)))
  refine (Finset.card_equiv φ.crossing fun c => ?_).symm
  rw [Finset.mem_filter, Finset.mem_filter, φ.state_carry_apply]
  exact and_congr_left' (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))

theorem label_carry (S : EnhancedState D) (d : D.Dart) :
    (φ.carry S).label (D'.dartCircle (φ.carry S).state (φ.isIsoVia.dartEquiv d)) =
      S.label (D.dartCircle S.state d) :=
  (φ.carries_carry S).2.1 d.1 d.2

theorem label_loop_carry (S : EnhancedState D) (l : Fin D.loops) :
    (φ.carry S).label (D'.loopCircle (φ.carry S).state (φ.loop l)) =
      S.label (D.loopCircle S.state l) :=
  (φ.carries_carry S).2.2 l

theorem isSplitOff_carry_iff {c : D.Crossing} {w : D.Dart} {ℓ : Bool} {T S : EnhancedState D} :
    IsSplitOff D' (φ.crossing c) (φ.isIsoVia.dartEquiv w) ℓ (φ.carry T) (φ.carry S) ↔
      IsSplitOff D c w ℓ T S := by
  have hs := φ.state_carry_apply
  have hc : ∀ d d', _ ↔ _ := φ.isIsoVia.dartCircle_dartEquiv_eq_iff S.state
  refine and_congr (by rw [hs]) (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · rw [funext_iff, funext_iff, ← φ.crossing.forall_congr_right]
    refine forall_congr' fun k => ?_
    rw [hs, Function.update_apply, Function.update_apply, hs,
      if_congr φ.crossing.apply_eq_iff_eq rfl rfl]
  · refine φ.isIsoVia.dartEquiv.surjective.exists.trans (exists_congr fun d => ?_)
    refine and_congr φ.crossing.apply_eq_iff_eq (and_congr (hc _ _) (not_congr ?_))
    rw [φ.isIsoVia.opp_dartEquiv]
    exact hc _ _
  · exact iff_of_eq (congrArg (· = ℓ) (φ.label_carry S w))
  · refine φ.isIsoVia.dartEquiv.surjective.forall.trans (forall_congr' fun d => ?_)
    refine imp_congr (not_congr (hc _ _)) ?_
    rw [φ.label_carry, φ.label_carry]
  · refine φ.loop.surjective.forall.trans (forall_congr' fun l => ?_)
    rw [φ.label_loop_carry, φ.label_loop_carry]

theorem label_arc_carry (S : EnhancedState D) (z : D.Edge) :
    (φ.carry S).label (D'.circleOf (φ.carry S).state (φ.arc z)) =
      S.label (D.circleOf S.state z) := by
  induction z using D.edge_cases with
  | dart d => exact φ.label_carry S d
  | loop l => exact φ.label_loop_carry S l

/-- The isotopy carries an enhanced state with the label of one circle changed. -/
theorem carry_update (S : EnhancedState D) (z : D.Edge) (b : Bool) :
    φ.carry ⟨S.state, Function.update S.label (D.circleOf S.state z) b⟩ =
      ⟨(φ.carry S).state, Function.update (φ.carry S).label
        (D'.circleOf (φ.carry S).state (φ.arc z)) b⟩ := by
  have h : ∀ z', Function.update (φ.carry S).label (D'.circleOf (φ.carry S).state (φ.arc z)) b
      (D'.circleOf (φ.carry S).state (φ.arc z')) =
        Function.update S.label (D.circleOf S.state z) b (D.circleOf S.state z') := fun z' => by
    have hz := φ.label_arc_carry S z'
    by_cases hc : D.circleOf S.state z' = D.circleOf S.state z
    · have e : D'.circleOf (φ.carry S).state (φ.arc z') = D'.circleOf (φ.carry S).state (φ.arc z) :=
        (φ.circleOf_arc_eq_iff S.state z' z).1 hc
      rw [e, hc, Function.update_self, Function.update_self]
    · have e : D'.circleOf (φ.carry S).state (φ.arc z') ≠ D'.circleOf (φ.carry S).state (φ.arc z) :=
        fun e => hc ((φ.circleOf_arc_eq_iff S.state z' z).2 e)
      rw [Function.update_of_ne hc, Function.update_of_ne e, hz]
  exact φ.carries_iff.1 ⟨φ.state_carry_apply S, fun c i => h (D.edgeOf (c, i)), fun l => h (.inr l)⟩

theorem edgeIncidence_carry (c : D.Crossing) (S T : EnhancedState D) :
    edgeIncidence mulCoeff comulCoeff D' (φ.crossing c) (φ.carry S) (φ.carry T) =
      edgeIncidence mulCoeff comulCoeff D c S T := by
  have hs := φ.state_carry_apply
  by_cases h : S.state c = false ∧ T.state c = true
  · rw [← natAbs_incidence_eq c S T h.1 h.2, ← natAbs_incidence_eq _ _ _ ((hs S c).trans h.1)
      ((hs T c).trans h.2), φ.incidence_carry]
    have hu : ∀ s, (reorderSign φ.crossing s).natAbs = 1 := fun s =>
      Int.natAbs_of_isUnit (isUnit_one.neg.pow _)
    rw [Int.natAbs_mul, Int.natAbs_mul, hu, hu, one_mul, one_mul]
  · have h0 : ∀ {P : PD} {c : P.Crossing} {S T : EnhancedState P},
        ¬ (S.state c = false ∧ T.state c = true) →
          edgeIncidence mulCoeff comulCoeff P c S T = 0 := fun {P c S T} h => by
      by_contra hne
      obtain ⟨h1, h2⟩ := edgeIncidence_ne_zero hne
      exact h ⟨h1, by rw [h2, Function.update_self]⟩
    rw [h0 h, h0 (by rwa [hs, hs])]

variable {f : EnhancedState D → R} {f' : EnhancedState D' → R} (hf : ∀ S, f' (φ.carry S) = f S)

include hf

theorem splitOff_carry (c : D.Crossing) (w : D.Dart) (ℓ : Bool) (S : EnhancedState D) :
    splitOff R D' (φ.crossing c) (φ.isIsoVia.dartEquiv w) ℓ f' (φ.carry S) =
      splitOff R D c w ℓ f S := by
  refine (Equiv.sum_comp φ.carry _).symm.trans
    (Finset.sum_congr rfl fun T _ => congrArg₂ (· * ·) (hf T) ?_)
  exact if_congr φ.isSplitOff_carry_iff rfl rfl

theorem basepointMap_carry (z : D.Edge) (S : EnhancedState D) :
    basepointMap R D' (φ.arc z) f' (φ.carry S) = basepointMap R D z f S := by
  rw [basepointMap_apply, basepointMap_apply, label_arc_carry, ← φ.carry_update, hf]

theorem edgeMap_carry (c : D.Crossing) (S : EnhancedState D) :
    edgeMap R D' (φ.crossing c) f' (φ.carry S) = edgeMap R D c f S := by
  rw [edgeMap_apply, edgeMap_apply, ← φ.carry.sum_comp]
  exact Finset.sum_congr rfl fun T _ => by rw [hf, φ.edgeIncidence_carry]

end Published3.Khovanov.CodeIsotopy

namespace Published3.Khovanov

open Diagram Diagram.PD KhovanovB CubeRelabel

variable {R : Type*} [CommRing R] {D D' : PD}

/-- Labelling the small circle, for chains with factors that do not depend on the smoothing of the
crossing. -/
theorem splitOff_mul (c : D.Crossing) (w : D.Dart) (ℓ : Bool) (f : EnhancedState D → R)
    (g : D.State → R) (S : EnhancedState D) :
    splitOff R D c w ℓ (fun T => f T * g (Function.update T.state c false)) S =
      splitOff R D c w ℓ f S * g S.state := by
  refine Eq.trans (Finset.sum_congr rfl fun T _ => ?_) (Finset.sum_mul _ _ _).symm
  show _ * ite _ _ _ = _ * ite _ _ _ * _
  split_ifs with h
  · rw [mul_one, mul_one, h.2.1]
  · rw [mul_zero, mul_zero, zero_mul]

/-- **Khovanov's map of a curl** commutes with isotopies. -/
theorem curlMap_isotopyMap (φ : CodeIsotopy D D') {d : D.Dart} (hd : D.edge d = D.rot d)
    (hu : D.isOver d = false)
    (hd' : D'.edge (φ.isIsoVia.dartEquiv d) = D'.rot (φ.isIsoVia.dartEquiv d))
    (hu' : D'.isOver (φ.isIsoVia.dartEquiv d) = false)
    {ψ : CodeIsotopy (D.resolve d.1 true) (D'.resolve (φ.crossing d.1) true)}
    (hψ : ψ.crossing = skipEquiv φ.crossing d.1)
    (hr : ∀ S, S.state d.1 = true →
      ψ.carry (S.restrict d.1 true) = (φ.carry S).restrict (φ.crossing d.1) true)
    (z : EnhancedState (D.resolve d.1 true) → R) :
    curlMap R hd' hu' (isotopyMap R ψ z) = isotopyMap R φ (curlMap R hd hu z) := by
  funext S
  obtain ⟨S, rfl⟩ := φ.carry.surjective S
  rw [isotopyMap_apply_carry]
  let g : D.State → R := fun s => reorderSign φ.crossing s
  have hincl : ∀ T, resolveIncl R D' (φ.crossing d.1) true (isotopyMap R ψ z) (φ.carry T) =
      resolveIncl R D d.1 true z T * g (Function.update T.state d.1 false) := fun T => by
    rw [resolveIncl_apply, resolveIncl_apply, φ.state_carry_apply]
    split_ifs with hT
    · rw [← hr T hT, isotopyMap_apply_carry, hψ]
      exact congrArg (fun n : ℤ => z _ * n) (reorderSign_skipEquiv φ.crossing d.1 T.state)
    · exact (zero_mul _).symm
  have hbase : ∀ T, basepointMap R D' (D'.edgeOf (φ.isIsoVia.dartEquiv d))
      (resolveIncl R D' (φ.crossing d.1) true (isotopyMap R ψ z)) (φ.carry T) =
        basepointMap R D (D.edgeOf d) (resolveIncl R D d.1 true z) T *
          g (Function.update T.state d.1 false) := fun T => by
    refine (φ.basepointMap_carry hincl (D.edgeOf d) T).trans ?_
    rw [basepointMap_apply, basepointMap_apply]
    split_ifs
    · rfl
    · exact (zero_mul _).symm
  refine (congrArg₂ (· - ·) ((φ.splitOff_carry hincl d.1 d true S).trans (splitOff_mul ..))
    ((φ.splitOff_carry hbase d.1 d false S).trans (splitOff_mul ..))).trans (sub_mul _ _ _).symm

/-- Khovanov's map of a curl commutes with isotopies, the diagram without the curl being given as
another code. -/
theorem exists_curlMap_isotopyMap (φ : CodeIsotopy D D') {d : D.Dart} (hd : D.edge d = D.rot d)
    (hu : D.isOver d = false) {d' : D'.Dart} (hd' : D'.edge d' = D'.rot d')
    (hu' : D'.isOver d' = false) (h : φ.isIsoVia.dartEquiv d = d') {P : PD}
    (hP : D.resolve d.1 true = P) :
    ∃ ψ : CodeIsotopy P (D'.resolve d'.1 true),
      (∀ (k : (D.resolve d.1 true).Crossing) (k' : P.Crossing), (k' : ℕ) = k →
        skip d'.1 (ψ.crossing k') = φ.crossing (skip d.1 k) ∧ ψ.turn k' = φ.turn (skip d.1 k)) ∧
      ∀ (R : Type*) [CommRing R] (z : EnhancedState P → R),
        curlMap R hd' hu' (isotopyMap R ψ z) =
          isotopyMap R φ (curlMap R hd hu fun T => z (T.cast hP)) := by
  subst h hP
  obtain ⟨ψ, h₁, h₂, h₃⟩ := φ.exists_resolve d.1 true
  refine ⟨ψ, ?_, fun R _ z => curlMap_isotopyMap φ hd hu hd' hu' h₁ h₃ z⟩
  rintro k k' hk
  obtain rfl := Fin.ext hk
  exact ⟨(congrArg (skip _) (Equiv.congr_fun h₁ k')).trans (skip_skipEquiv _ _ k'), congrFun h₂ k'⟩

section Bigon

variable (φ : CodeIsotopy D D')

/-- The component of the differential at a crossing commutes with isotopies. -/
theorem differentialComponent_isotopyMap (c : D.Crossing) (f : EnhancedState D → R) :
    differentialComponent R D' (φ.crossing c) (isotopyMap R φ f) =
      isotopyMap R φ (differentialComponent R D c f) := by
  funext S
  obtain ⟨S, rfl⟩ := φ.carry.surjective S
  rw [isotopyMap_apply_carry]
  refine (Equiv.sum_comp φ.carry _).symm.trans (Eq.trans (Finset.sum_congr rfl fun T _ => ?_)
    (Finset.sum_mul _ _ _).symm)
  refine (congrArg₂ (· * ·) (isotopyMap_apply_carry φ f T) (if_congr (by
    rw [φ.state_carry_apply, φ.state_carry_apply]) (congrArg Int.cast (φ.incidence_carry T S))
      rfl)).trans ?_
  show _ * ite _ _ _ = f T * ite _ (incidence D T S : R) _ * _
  split_ifs
  · have h := mul_reorderSign_mul_reorderSign φ T.state (f T)
    push_cast
    linear_combination (reorderSign φ.crossing S.state * incidence D T S : R) * h
  · rw [mul_zero, mul_zero, zero_mul]

section First

variable {c : D.Crossing} (hc : (c : ℕ) = 0) (hc' : (φ.crossing c : ℕ) = 0)

include hc hc'

/-- Labelling the small circle at the first crossing commutes with isotopies. -/
theorem splitOff_isotopyMap (w : D.Dart) (ℓ : Bool) (f : EnhancedState D → R) :
    splitOff R D' (φ.crossing c) (φ.isIsoVia.dartEquiv w) ℓ (isotopyMap R φ f) =
      isotopyMap R φ (splitOff R D c w ℓ f) := by
  funext S
  obtain ⟨S, rfl⟩ := φ.carry.surjective S
  rw [isotopyMap_apply_carry, ← splitOff_mul c w ℓ f fun s => reorderSign φ.crossing s]
  exact φ.splitOff_carry (fun T => (isotopyMap_apply_carry φ f T).trans
    (congrArg (fun n : ℤ => f T * n) (reorderSign_update_first hc hc' _ _).symm)) c w ℓ S

/-- The chains of a smoothing of the first crossing commute with isotopies. -/
theorem resolveIncl_isotopyMap {b : Bool}
    {ψ : CodeIsotopy (D.resolve c b) (D'.resolve (φ.crossing c) b)}
    (hψ : ψ.crossing = skipEquiv φ.crossing c)
    (hr : ∀ S, S.state c = b → ψ.carry (S.restrict c b) = (φ.carry S).restrict (φ.crossing c) b)
    (z : EnhancedState (D.resolve c b) → R) :
    resolveIncl R D' (φ.crossing c) b (isotopyMap R ψ z) =
      isotopyMap R φ (resolveIncl R D c b z) := by
  funext S
  obtain ⟨S, rfl⟩ := φ.carry.surjective S
  rw [isotopyMap_apply_carry, resolveIncl_apply, resolveIncl_apply, φ.state_carry_apply]
  split_ifs with hS
  · rw [← hr S hS, isotopyMap_apply_carry, hψ, ← reorderSign_update_first hc hc' S.state false]
    exact congrArg (fun n : ℤ => z _ * n) (reorderSign_skipEquiv φ.crossing c S.state)
  · exact (zero_mul _).symm

end First

/-- **Khovanov's map of a second move** commutes with isotopies. -/
theorem exists_bigonMap_isotopyMap {a b : D.Dart} {a' : (D.resolve b.1 true).Crossing}
    (h : IsBigon D a b a') {a₀ b₀ : D'.Dart} {a₁ : (D'.resolve b₀.1 true).Crossing}
    (h' : IsBigon D' a₀ b₀ a₁) (ha : φ.isIsoVia.dartEquiv a = a₀)
    (hb : φ.isIsoVia.dartEquiv b = b₀) :
    ∃ ψ : CodeIsotopy ((D.resolve b.1 true).resolve a' false)
        ((D'.resolve b₀.1 true).resolve a₁ false),
      (∀ k, skip b₀.1 (skip a₁ (ψ.crossing k)) = φ.crossing (skip b.1 (skip a' k))) ∧
      (∀ k, ψ.turn k = φ.turn (skip b.1 (skip a' k))) ∧
      ∀ (R : Type*) [CommRing R] (o : ((D.resolve b.1 true).resolve a' false).Orientation)
        (o' : ((D'.resolve b₀.1 true).resolve a₁ false).Orientation),
        (∀ c i, o'.out (ψ.crossing c, i + ψ.turn c) = o.out (c, i)) → ∀ z : _ → R,
        bigonMap R h' o' (isotopyMap R ψ z) = isotopyMap R φ (bigonMap R h o z) := by
  subst ha hb
  obtain ⟨ψ₁, h₁, h₂, h₃⟩ := φ.exists_resolve b.1 true
  have skip_eq : ∀ {P : PD} {a b : P.Dart} {a' : (P.resolve b.1 true).Crossing},
      IsBigon P a b a' → skip b.1 a' = a.1 := fun h => Fin.ext ((skip_val _ _).trans (by
    rw [h.val_right, if_neg (Nat.not_lt_zero _), h.val_left]
    exact congrArg (· + 1) h.val_resolve))
  have hs₁ : ∀ k, skip (φ.crossing b.1) (ψ₁.crossing k) = φ.crossing (skip b.1 k) := fun k =>
    (congrArg (skip (φ.crossing b.1)) (Equiv.congr_fun h₁ k)).trans (skip_skipEquiv _ _ k)
  obtain rfl : ψ₁.crossing a' = a₁ := skip_injective (φ.crossing b.1)
    ((hs₁ a').trans ((congrArg φ.crossing (skip_eq h)).trans (skip_eq h').symm))
  obtain ⟨ψ₂, k₁, k₂, k₃⟩ := ψ₁.exists_resolve a' false
  refine ⟨ψ₂, fun k => ?_, fun k => ?_, fun R _ o o' ho z => ?_⟩
  · exact (congrArg (skip _) ((congrArg (skip _) (Equiv.congr_fun k₁ k)).trans
      (skip_skipEquiv _ _ k))).trans (hs₁ _)
  · exact (congrFun k₂ k).trans (congrFun h₂ _)
  have hsign : (fun S => ((S.homologicalDegree o').negOnePow : ℤ) • isotopyMap R ψ₂ z S) =
      isotopyMap R ψ₂ fun S => ((S.homologicalDegree o).negOnePow : ℤ) • z S := by
    funext S
    obtain ⟨S, rfl⟩ := ψ₂.carry.surjective S
    refine (congrArg (fun n : ℤ => (n.negOnePow : ℤ) • isotopyMap R ψ₂ z (ψ₂.carry S))
      (ψ₂.homologicalDegree_carry ho S)).trans ?_
    rw [isotopyMap_apply_carry, isotopyMap_apply_carry, smul_mul_assoc]
  have h₀ : resolveIncl R D' (φ.crossing b.1) true (resolveIncl R _ (ψ₁.crossing a') false
      fun S => ((S.homologicalDegree o').negOnePow : ℤ) • isotopyMap R ψ₂ z S) =
      isotopyMap R φ (resolveIncl R D b.1 true (resolveIncl R _ a' false
        fun S => ((S.homologicalDegree o).negOnePow : ℤ) • z S)) := by
    rw [hsign, resolveIncl_isotopyMap ψ₁ h.val_resolve h'.val_resolve k₁ k₃,
      resolveIncl_isotopyMap φ h.val_right h'.val_right h₁ h₃]
  refine (congrArg (fun y => y - splitOff R D' (φ.crossing b.1) (φ.isIsoVia.dartEquiv a) false
    (differentialComponent R D' (φ.crossing a.1) y)) h₀).trans ?_
  rw [differentialComponent_isotopyMap, splitOff_isotopyMap φ h.val_right h'.val_right, ← map_sub]
  rfl

end Bigon

variable {P P' Q Q' : PD}

/-- An isotopy that keeps the order of the crossings carries chains along without signs. -/
theorem isotopyMap_apply_carry_of_eq_one {φ : CodeIsotopy P Q}
    (hφ : ∀ s, reorderSign φ.crossing s = 1) (z : EnhancedState P → R) (S : EnhancedState P) :
    isotopyMap R φ z (φ.carry S) = z S := by
  rw [isotopyMap_apply_carry, hφ, Int.cast_one, mul_one]

section Triangle

variable {α : CodeIsotopy P Q} {β : CodeIsotopy P' Q'} (hα : ∀ s, reorderSign α.crossing s = 1)
  (hβ : ∀ s, reorderSign β.crossing s = 1)

include hα

/-- The map `β` of a third move commutes with isotopies that keep the order of the crossings. -/
theorem edgeCap_isotopyMap (a b : P.Crossing) (x : P.Dart) (z : EnhancedState P → R) :
    edgeCap R Q (α.crossing a) (α.crossing b) (α.isIsoVia.dartEquiv x) (isotopyMap R α z) =
      isotopyMap R α (edgeCap R P a b x z) := by
  funext S
  obtain ⟨S, rfl⟩ := α.carry.surjective S
  rw [isotopyMap_apply_carry_of_eq_one hα]
  exact α.splitOff_carry (α.edgeMap_carry (isotopyMap_apply_carry_of_eq_one hα z) b) a x false S

/-- The parts of a chain on isotopic diagrams. -/
theorem partOver_isotopyMap {p : P.State → Prop} {q : Q.State → Prop} [DecidablePred p]
    [DecidablePred q] (hpq : ∀ S : EnhancedState P, q (α.carry S).state ↔ p S.state)
    (z : EnhancedState P → R) :
    partOver R Q q (isotopyMap R α z) = isotopyMap R α (partOver R P p z) := by
  funext S
  obtain ⟨S, rfl⟩ := α.carry.surjective S
  have h : ∀ (P : PD) (p : P.State → Prop) [DecidablePred p] (z : EnhancedState P → R) S,
      partOver R P p z S = if p S.state then z S else 0 := fun P p _ z S => by
    rw [partOver, LinearMap.pi_apply]
    split_ifs <;> rfl
  rw [isotopyMap_apply_carry_of_eq_one hα, h, h, isotopyMap_apply_carry_of_eq_one hα]
  exact if_congr (hpq S) rfl rfl

include hβ

variable (hl : ∀ (l : Fin P.loops) (l' : Fin P'.loops),
  (β.loop l' : ℕ) = α.loop l ↔ (l' : ℕ) = l)

variable {a b c : P.Crossing} {x y z : P.Dart} {e : P.Crossing ≃ P'.Crossing}
  {r : P.Crossing → ZMod 4} {Ψ : P.Dart → P'.Dart} {a₁ b₁ c₁ : Q.Crossing} {x₁ y₁ z₁ : Q.Dart}
  {e₁ : Q.Crossing ≃ Q'.Crossing} {r₁ : Q.Crossing → ZMod 4} {Ψ₁ : Q.Dart → Q'.Dart}

omit hα hβ in
include hl in
/-- The planar isotopy of the smoothed diagrams, on isotopic diagrams. -/
theorem isCarriedTo_carry_iff (he : ∀ k, β.crossing (e k) = e₁ (α.crossing k))
    (hΨ : ∀ u, β.isIsoVia.dartEquiv (Ψ u) = Ψ₁ (α.isIsoVia.dartEquiv u)) {a' b' c' : P'.Crossing}
    (S : EnhancedState P) (S' : EnhancedState P') :
    StatementNotions.IsCarriedTo (α.crossing a) (α.crossing b) (α.crossing c) (β.crossing a')
        (β.crossing b') (β.crossing c') (α.isIsoVia.dartEquiv x) (α.isIsoVia.dartEquiv y)
        (α.isIsoVia.dartEquiv z) e₁ Ψ₁ (α.carry S) (β.carry S') ↔
      StatementNotions.IsCarriedTo a b c a' b' c' x y z e Ψ S S' := by
  have hm : ∀ u, α.isIsoVia.dartEquiv u ∈ ({α.isIsoVia.dartEquiv x, α.isIsoVia.dartEquiv y,
      α.isIsoVia.dartEquiv z} : Finset _) ↔ u ∈ ({x, y, z} : Finset _) := fun u => by simp
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · simp only [α.state_carry_apply, β.state_carry_apply]
  · refine α.crossing.surjective.forall.trans (forall_congr' fun k => imp_congr (by simp) ?_)
    rw [← he, α.state_carry_apply, β.state_carry_apply]
  · refine α.isIsoVia.dartEquiv.surjective.forall.trans (forall_congr' fun u => ?_)
    rw [α.isIsoVia.edge_dartEquiv, hm, hm, ← hΨ]
    exact imp_congr_right fun _ => imp_congr_right fun _ =>
      iff_of_eq (congrArg₂ (· = ·) (β.label_carry S' _) (α.label_carry S u))
  · refine α.loop.surjective.forall.trans (forall_congr' fun l => β.loop.surjective.forall.trans
      (forall_congr' fun l' => imp_congr (hl l l') ?_))
    exact iff_of_eq (congrArg₂ (· = ·) (β.label_loop_carry S' l') (α.label_loop_carry S l))

include hl in
/-- **Khovanov's isomorphism of a third move** commutes with isotopies that keep the order of the
crossings. -/
theorem triangleMap_isotopyMap_iff (h : IsTriangle P P' a b c x y z e r Ψ)
    (h₁ : IsTriangle Q Q' a₁ b₁ c₁ x₁ y₁ z₁ e₁ r₁ Ψ₁) (ha : α.crossing a = a₁)
    (hb : α.crossing b = b₁) (hc : α.crossing c = c₁) (hx : α.isIsoVia.dartEquiv x = x₁)
    (hy : α.isIsoVia.dartEquiv y = y₁) (hz : α.isIsoVia.dartEquiv z = z₁)
    (he : ∀ k, β.crossing (e k) = e₁ (α.crossing k))
    (hr : ∀ k, r k + β.turn (e k) = α.turn k + r₁ (α.crossing k))
    (v : EnhancedState P → R) (w : EnhancedState P' → R) :
    (∃ hv, isotopyMap R β w = triangleMap R h₁ ⟨isotopyMap R α v, hv⟩) ↔
      ∃ hv, w = triangleMap R h ⟨v, hv⟩ := by
  subst ha hb hc hx hy hz
  have hdart : ∀ k i, β.isIsoVia.dartEquiv (e k, i + r k) =
      (e₁ (α.crossing k), i + α.turn k + r₁ (α.crossing k)) := fun k i => by
    refine Prod.ext (he k) ?_
    show i + r k + β.turn (e k) = _
    rw [add_assoc, hr, add_assoc]
  have hΨ : ∀ u, β.isIsoVia.dartEquiv (Ψ u) = Ψ₁ (α.isIsoVia.dartEquiv u) := fun u => by
    obtain ⟨-, -, -, -, -, -, -, -, hΨ, -⟩ := h.isOmega3At
    obtain ⟨-, -, -, -, -, -, -, -, hΨ₁, -⟩ := h₁.isOmega3At
    have hπ : Q.trianglePerm (α.isIsoVia.dartEquiv x) (α.isIsoVia.dartEquiv y)
        (α.isIsoVia.dartEquiv z) (α.isIsoVia.dartEquiv u) =
          α.isIsoVia.dartEquiv (P.trianglePerm x y z u) := by
      simp only [trianglePerm, Equiv.Perm.mul_apply, α.isIsoVia.rot_dartEquiv,
        α.isIsoVia.opp_dartEquiv, α.isIsoVia.dartEquiv.injective.swap_apply]
    rw [hΨ, hΨ₁, hπ, hdart]
    rfl
  have hJ : ∀ u, StatementNotions.triangleIdentification R h₁.fst_x h₁.fst_y_z h₁.isOver_x h₁.isOver_y
      h₁.isOver_z rfl rfl rfl h₁.isOmega3At (isotopyMap R α u) =
        isotopyMap R β (StatementNotions.triangleIdentification R h.fst_x h.fst_y_z h.isOver_x
          h.isOver_y h.isOver_z rfl rfl rfl h.isOmega3At u) := fun u => funext fun S' => by
    obtain ⟨S', rfl⟩ := β.carry.surjective S'
    rw [isotopyMap_apply_carry_of_eq_one hβ]
    refine (Equiv.sum_comp α.carry _).symm.trans (Finset.sum_congr rfl fun T _ =>
      congrArg₂ (· * ·) (isotopyMap_apply_carry_of_eq_one hα u T) (if_congr ?_ rfl rfl))
    rw [← he, ← he, ← he]
    exact isCarriedTo_carry_iff hl he hΨ T S'
  have hV := partOver_isotopyMap (R := R) hα
    (p := fun s => s a = true ∧ s b = false ∧ s c = false)
    (q := fun s => s (α.crossing a) = true ∧ s (α.crossing b) = false ∧ s (α.crossing c) = false)
    fun S => by rw [α.state_carry_apply, α.state_carry_apply, α.state_carry_apply]
  have hW := partOver_isotopyMap (R := R) hα (p := fun s => s c = true)
    (q := fun s => s (α.crossing c) = true) fun S => by rw [α.state_carry_apply]
  have hinj := (bijective_isotopyMap (R := R) α).1
  have hb : (e₁ (α.crossing b), (α.isIsoVia.dartEquiv x).2 + 2 + r₁ (α.crossing b)) =
      β.isIsoVia.dartEquiv (e b, x.2 + 2 + r b) := by
    rw [hdart]
    refine Prod.ext rfl (congrArg (· + _) ?_)
    show x.2 + α.turn x.1 + 2 = _
    rw [h.fst_x, add_right_comm]
  have hval : ∀ hv hv₁, triangleMap R h₁ ⟨isotopyMap R α v, hv₁⟩ =
      isotopyMap R β (triangleMap R h ⟨v, hv⟩) := fun hv hv₁ => by
    have key : ∀ {P P' : PD} {a b c : P.Crossing} {x y z : P.Dart} {e : P.Crossing ≃ P'.Crossing}
        {r : P.Crossing → ZMod 4} {Ψ : P.Dart → P'.Dart} (h : IsTriangle P P' a b c x y z e r Ψ)
        {J} (_ : J = StatementNotions.triangleIdentification R h.fst_x h.fst_y_z h.isOver_x h.isOver_y
          h.isOver_z rfl rfl rfl h.isOmega3At) (v) (hv), triangleMap R h ⟨v, hv⟩ =
          J (partOver R P (fun s => s a = true ∧ s b = false ∧ s c = false) v) +
            edgeCap R P' (e a) (e b) (e b, x.2 + 2 + r b)
              (J (partOver R P (fun s => s a = true ∧ s b = false ∧ s c = false) v)) +
            J (partOver R P (fun s => s c = true) v) := by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ rfl _ _
      rfl
    rw [key h₁ rfl, key h rfl, hV, hW, hJ, hJ, hb, ← he, ← he, edgeCap_isotopyMap hβ, map_add,
      map_add]
  have hmem : isotopyMap R α v ∈ (triangleMap R h₁).domain ↔ v ∈ (triangleMap R h).domain := by
    refine (bijective_isotopyMap (R := R) α).2.exists.trans (exists_congr fun u => ?_)
    rw [← hinj.eq_iff]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, hV, hW,
      edgeCap_isotopyMap hα]
  exact ⟨fun ⟨hv, hw⟩ => ⟨hmem.1 hv, (bijective_isotopyMap β).1 (hw.trans (hval _ hv))⟩,
    fun ⟨hv, hw⟩ => ⟨hmem.2 hv, (congrArg _ hw).trans (hval hv _).symm⟩⟩

end Triangle

end Published3.Khovanov
