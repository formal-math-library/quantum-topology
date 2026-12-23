/-
The discs with given ends for near almost complex structures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SameDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NeckLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.NearDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Limits

/-!
# The discs for a near structure

If the discs with given ends are known and regular for one almost complex structure, they are known
for all near ones: there is one for each, up to the symmetries, with the same classes.

## Main definitions

* `KnotContact.LinkDisc.HasEnds D a c s`: the ends of a disc.

## Main results

* `KnotContact.LinkDisc.exists_census`: the discs for structures that converge.
* `KnotContact.LinkDisc.eventually_hasClasses`: near discs have the same classes.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.LinkDisc

open Compactness

/-- A sequence that converges, from members near the limit. -/
private theorem exists_tendsto {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {P : ℕ → α → Prop} (h : ∀ U ∈ l, ∀ᶠ n in atTop, ∃ x ∈ U, P n x) :
    ∃ x : ℕ → α, Tendsto x atTop l ∧ ∀ᶠ n in atTop, P n (x n) := by
  classical
  obtain ⟨U, hU⟩ := l.exists_antitone_basis
  obtain ⟨-, x₀, -⟩ := (h univ univ_mem).exists
  let k (n : ℕ) : ℕ := Nat.findGreatest (fun k => ∃ x ∈ U k, P n x) n
  have hk : ∀ᶠ n in atTop, ∃ x ∈ U (k n), P n x := (h _ (hU.mem 0)).mono fun n hn =>
    Nat.findGreatest_spec (P := fun k => ∃ x ∈ U k, P n x) (Nat.zero_le n) hn
  have : Nonempty α := ⟨x₀⟩
  choose! x hx hx' using fun n (hn : ∃ x ∈ U (k n), P n x) => hn
  refine ⟨x, hU.tendsto_right_iff.2 fun m _ => ?_, hk.mono hx'⟩
  filter_upwards [hk, h _ (hU.mem m), eventually_ge_atTop m] with n h1 h2 h3
  exact hU.antitone (Nat.le_findGreatest h3 h2) (hx n h1)

variable {K : SpaceKnot} {p : Space}

/-- The disc has the chord `a` at infinity and the chords `c i` at its finite punctures, which are
positive where `s i` is true. -/
def HasEnds {J : Phase → Phase →L[ℝ] Phase} (D : LinkDisc K p J) (a : LinkChord K p) {k : ℕ}
    (c : Fin k → LinkChord K p) (s : Fin k → Bool) : Prop :=
  D.top = a ∧ ∃ h : D.arity = k,
    ∀ i, D.chord i = c (Fin.cast h i) ∧ D.isPositive i = s (Fin.cast h i)

section Ends

variable {J J' : Phase → Phase →L[ℝ] Phase} {D : LinkDisc K p J} {a : LinkChord K p} {k : ℕ}
  {c : Fin k → LinkChord K p} {s : Fin k → Bool}

private theorem HasEnds.hasSameEnds (h : D.HasEnds a c s) {E : LinkDisc K p J'}
    (hE : E.HasEnds a c s) : D.HasSameEnds E := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5, h6⟩ := hE
  exact ⟨h1.trans h4.symm, h2.trans h5.symm, fun i =>
    ⟨(h3 i).1.trans (h6 (i.cast _)).1.symm, (h3 i).2.trans (h6 (i.cast _)).2.symm⟩⟩

private theorem HasEnds.of_hasSameEnds {E : LinkDisc K p J'} (h : E.HasSameEnds D)
    (hD : D.HasEnds a c s) : E.HasEnds a c s := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5, h6⟩ := hD
  exact ⟨h1.trans h4, h2.trans h5, fun i =>
    ⟨(h3 i).1.trans (h6 (i.cast _)).1, (h3 i).2.trans (h6 (i.cast _)).2⟩⟩

private theorem HasEnds.of_isSame {E : LinkDisc K p J} (h : E.IsSame D) (hE : E.HasEnds a c s) :
    D.HasEnds a c s := by
  obtain ⟨α, -, β, γ, -, h1, h2, h3, -⟩ := h
  refine .of_hasSameEnds ⟨h2.symm, h1.symm, fun i => ?_⟩ hE
  exact ⟨(h3 (i.cast _)).1, (h3 (i.cast _)).2.1⟩

/-- The shape depends on the ends alone. -/
private theorem HasEnds.shape (h : D.HasEnds a c s) {E : LinkDisc K p J'} (hE : E.HasEnds a c s) :
    (D.IsDifferentialShape → E.IsDifferentialShape) ∧ (D.IsProductShape → E.IsProductShape) := by
  obtain ⟨h1, h2, h3⟩ := h.hasSameEnds hE
  refine ⟨fun h4 i => (h3 (i.cast h2.symm)).2.symm.trans (h4 _), fun ⟨h4, h5, h6, h7, h8⟩ => ?_⟩
  have h9 : 0 < E.arity := h2 ▸ h5
  have h10 : (⟨D.arity - 1, by lia⟩ : Fin D.arity) =
      Fin.cast h2.symm ⟨E.arity - 1, by lia⟩ := Fin.ext (by simp [h2])
  rw [h10, (h3 _).2] at h6
  rw [h10, (h3 _).1] at h7
  exact ⟨h1 ▸ h4, h9, h6, h7, fun i hi =>
    (h3 (i.cast h2.symm)).2.symm.trans (h8 _ (by simpa [h2] using hi))⟩

/-- Discs with the same ends are the same when they are the same maps up to symmetries. -/
private theorem HasEnds.isSame_iff (hp : ∀ s, K 0 s ≠ p) (h : D.HasEnds a c s)
    {E E' : LinkDisc K p J'} (hE : E.HasEnds a c s) (hE' : E'.HasEnds a c s)
    (hD : D.IsDifferentialShape ∨ D.IsProductShape) : E.IsSame E' ↔
      HalfMap.IsMoved (Units.posSubgroup ℝ) E.isDisc.halfMap E'.isDisc.halfMap :=
  LinkDisc.isSame_iff hp (hD.imp (fun hD => ⟨(h.shape hE).1 hD, (h.shape hE').1 hD⟩)
    fun hD => ⟨(h.shape hE).2 hD, (h.shape hE').2 hD⟩)

end Ends

/-- Data of the finite punctures of discs with the same ends. -/
private theorem iff_cast {P : ∀ k, (Fin k → ℝ) → (Fin k → LinkChord K p) → (Fin k → Bool) → Prop}
    {m n : ℕ} (h : m = n) {x : Fin m → ℝ} {c : Fin m → LinkChord K p} {s : Fin m → Bool}
    {c' : Fin n → LinkChord K p} {s' : Fin n → Bool}
    (hc : ∀ i, c i = c' (i.cast h) ∧ s i = s' (i.cast h)) :
    P m x c s ↔ P n (fun i => x (i.cast h.symm)) c' s' := by
  subst h
  obtain rfl : c = c' := funext fun i => (hc i).1
  obtain rfl : s = s' := funext fun i => (hc i).2
  rfl

section Setting

variable {J J' : Phase → Phase →L[ℝ] Phase} {R : ℝ}

/-- The target of a cylindrical structure. -/
private def targetOf (J : Phase → Phase →L[ℝ] Phase) : Target :=
  ⟨J, fun x => ‖x.2‖⁻¹⟩

private theorem targetOf_mem : targetOf J ∈ cylindricalTargets J :=
  ⟨eqOn_refl _ _, eqOn_refl _ _⟩

/-- The cylinders at the finite ends of a disc. -/
private def ends (D : LinkDisc K p J) (i : Fin D.arity) :
    Chord (conormalCone K ∪ fibreCone p) × Bool :=
  (.ofLinkChord (D.chord i), D.isPositive i)

/-- The punctures of a disc with the ends of `D`. -/
private def points {D : LinkDisc K p J} {E : LinkDisc K p J'} (h : E.HasSameEnds D)
    (i : Fin D.arity) : ℝ :=
  E.puncture (i.cast h.2.choose.symm)

/-- A disc on a link with the ends of `D` is a disc of the setting. -/
private theorem HasSameEnds.isEndDisc {D : LinkDisc K p J} {E : LinkDisc K p J'}
    (h : E.HasSameEnds D) (hR : ∀ x ∈ conormalCone K ∪ fibreCone p, ‖x.1‖ ≤ R) (h₀ : 0 ≤ R)
    (hstd : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      J' x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))) :
    IsEndDisc (targetOf J') (conormalCone K ∪ fibreCone p) R (chordCylinders _) (points h)
      (.ofLinkChord D.top, false) D.ends E.toFun := by
  have he (i) : Function.extend E.puncture E.ends (fun _ => (.ofLinkChord E.top, false))
      (E.puncture i) = E.ends i := E.puncture_strictMono.injective.extend_apply _ _ i
  refine (iff_cast (P := fun k x c s => IsEndDisc (targetOf J') (conormalCone K ∪ fibreCone p) R
    (chordCylinders _) x (.ofLinkChord D.top, false) (fun i => (.ofLinkChord (c i), s i)) E.toFun)
      h.2.choose h.2.choose_spec).1 ?_
  rw [← h.1]
  exact ⟨E.puncture_strictMono.injective, _, _, by simp, he,
    hasCylinderEnds_of_isDisc targetOf_mem hR h₀ hstd E.isDisc he⟩

end Setting

variable {J : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase} {R : ℝ}

/-- Discs that converge on the open half plane converge at all points. -/
private theorem tendstoDisc (hnd : HasMorseLinkChords K p) (hJ : ∀ n, IsAdmissible (J n))
    (hJ₀ : IsAdmissible J₀) (h : StructureTendsto R J J₀) {D : LinkDisc K p J₀}
    {E : ∀ n, LinkDisc K p (J n)} (hE : ∀ n, (E n).HasSameEnds D)
    (hlim : Tendsto (fun n => (E n).isDisc.halfMap) atTop (𝓝 D.isDisc.halfMap)) :
    TendstoDisc (fun n => {z | z ∈ upperHalf ∧ ∀ i, z ≠ points (hE n) i})
      (fun n => points (hE n)) (fun n => (E n).toFun) D.puncture D.toFun := by
  obtain ⟨R', h0, hR, hstd₀, hstd, -, hset⟩ := h.exists_isSetting hJ₀ hJ hnd
  refine hset.tendstoDisc (fun n => ⟨Or.inr ⟨n, targetOf_mem⟩, (hE n).isEndDisc hR h0 (hstd n)⟩)
    ⟨Or.inl targetOf_mem, HasSameEnds.isEndDisc ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩ hR h0 hstd₀⟩
    (h.tendstoTarget (fun n => targetOf_mem) targetOf_mem) (fun n i j hij => ?_) ?_
  · exact (E n).puncture_strictMono (D.puncture_strictMono.lt_iff_lt.1 hij)
  · exact (Gluing.tendstoLocallyUniformlyOn_iff_tendsto (fun _ _ => rfl) fun _ => rfl).2 hlim

/-- A disc that is rigid is no cylinder. -/
private theorem sum_action_lt {𝒯 : Set Target}
    (h : IsSetting 𝒯 (conormalCone K ∪ fibreCone p) R
      (chordCylinders (conormalCone K ∪ fibreCone p))) {T : Target} (hT : T ∈ 𝒯)
    {J : Phase → Phase →L[ℝ] Phase} {D : LinkDisc K p J}
    (hD : IsEndDisc T (conormalCone K ∪ fibreCone p) R (chordCylinders _)
      D.puncture (.ofLinkChord D.top, false) D.ends D.toFun) (hdim : D.dimension ≠ 0)
    (h1 : D.arity = 1) :
    ∑ i, (chordCylinders _).action (D.ends i) <
      (chordCylinders (conormalCone K ∪ fibreCone p)).action (.ofLinkChord D.top, false) := by
  refine (hD.sum_action_le h hT).lt_of_ne fun h2 => hdim ?_
  obtain ⟨k, x, hx, s, u, c, a, _, _, _, _, _, _, _, _⟩ := D
  obtain rfl : k = 1 := h1
  have h3 := Prod.ext_iff.1 (hD.eq_of_action_eq h hT (by simpa using h2))
  obtain rfl : a 0 = c := LinkChord.ext (congrArg Chord.start h3.1) (congrArg Chord.length h3.1)
  have h4 : s 0 = false := h3.2
  simp [dimension, h4]

/-- Discs that are the same tend to discs that are the same. -/
private theorem isMoved_of_tendsto (hnd : HasMorseLinkChords K p)
    (hJ : ∀ n, IsAdmissible (J n)) (hJ₀ : IsAdmissible J₀) (h : StructureTendsto R J J₀)
    {D D' : LinkDisc K p J₀} (hdim : D'.dimension ≠ 0) {E E' : ∀ n, LinkDisc K p (J n)}
    (hE : ∀ n, (E n).HasSameEnds D)
    (hlim : Tendsto (fun n => (E n).isDisc.halfMap) atTop (𝓝 D.isDisc.halfMap))
    (hlim' : Tendsto (fun n => (E' n).isDisc.halfMap) atTop (𝓝 D'.isDisc.halfMap))
    (hEE' : ∀ n, HalfMap.IsMoved (Units.posSubgroup ℝ) (E n).isDisc.halfMap
      (E' n).isDisc.halfMap) :
    HalfMap.IsMoved (Units.posSubgroup ℝ) D.isDisc.halfMap D'.isDisc.halfMap := by
  obtain ⟨R', h0, hR, hstd₀, hstd, h𝒯, hset⟩ := h.exists_isSetting hJ₀ hJ hnd
  choose g c hc hEE' using hEE'
  have hD (D : LinkDisc K p J₀) : IsEndDisc (targetOf J₀) (conormalCone K ∪ fibreCone p) R'
      (chordCylinders _) D.puncture (.ofLinkChord D.top, false) D.ends D.toFun :=
    HasSameEnds.isEndDisc ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩ hR h0 hstd₀
  obtain ⟨φ, g₀, c₀, -, hc₀, ⟨-, -, h1⟩ | ⟨i, hi, -⟩⟩ := hset.exists_seen_move
    (fun n => ⟨Or.inr ⟨n, targetOf_mem⟩, (hE n).isEndDisc hR h0 (hstd n)⟩)
    ⟨Or.inl targetOf_mem, hD D⟩ (h.tendstoTarget (fun n => targetOf_mem) targetOf_mem)
    (T'' := fun _ => targetOf J₀) (b' := D.puncture) (by simp) (by simp) (fun _ _ => rfl)
    (tendstoDisc hnd hJ hJ₀ h hE hlim).tendstoStar (U := fun n => (E n).isDisc.halfMap)
    (fun _ _ => rfl) (Or.inl targetOf_mem) (hD D') (sum_action_lt hset (Or.inl targetOf_mem) (hD D')
      hdim) (W := D'.isDisc.halfMap) (fun _ => rfl) (g := g) (p := fun n => c n) hc
    (h.tendstoTarget (fun n => (isFamily_cylindricalTargets (hJ n).1).scale_mem _ targetOf_mem _
      (inv_pos.2 (hc n))) targetOf_mem) (by simpa only [hEE'] using hlim')
  · exact ⟨g₀, Units.mk0 c₀ hc₀.ne', hc₀, ContinuousMap.ext fun z => (h1 z).symm⟩
  · exact absurd hi (notMem_empty i)

/-- **The discs for near structures.**  Let the discs `D i` for `J₀` be regular and rigid, and let
discs with their ends for structures that converge to `J₀` have limits among them.  Then for large
`n` the discs for `J n` with these ends are, up to the symmetries, one near each `D i`. -/
theorem exists_census {a : LinkChord K p} {k : ℕ} {c : Fin k → LinkChord K p} {s : Fin k → Bool}
    (hnd : HasMorseLinkChords K p) (hJ : ∀ n, IsAdmissible (J n))
    (hJ₀ : IsAdmissible J₀) (h : StructureTendsto R J J₀) {ι : Type*} [Finite ι]
    {D : ι → LinkDisc K p J₀} (hreg : ∀ i, (D i).IsRegular) (hdim : ∀ i, (D i).dimension = 1)
    (hD : ∀ i, (D i).HasEnds a c s)
    (hshape : (∀ i, (D i).IsDifferentialShape) ∨ ∀ i, (D i).IsProductShape)
    (hinj : ∀ i j, (D i).IsSame (D j) → i = j)
    (hlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ E : ∀ n, LinkDisc K p (J (φ n)),
      (∀ n, (E n).HasEnds a c s) → ∃ (i : ι) (ψ : ℕ → ℕ) (E' : ∀ n, LinkDisc K p (J (φ (ψ n)))),
        StrictMono ψ ∧ (∀ n, (E (ψ n)).IsSame (E' n)) ∧
          Tendsto (fun n => (E' n).isDisc.halfMap) atTop (𝓝 (D i).isDisc.halfMap)) :
    ∃ (N : ℕ) (E : ∀ n, ι → LinkDisc K p (J (n + N))),
      (∀ i, Tendsto (fun n => (E n i).isDisc.halfMap) atTop (𝓝 (D i).isDisc.halfMap)) ∧
      ∀ n, (∀ i, (E n i).HasEnds a c s) ∧ (∀ i j, (E n i).IsSame (E n j) → i = j) ∧
        ∀ D' : LinkDisc K p (J (n + N)), D'.HasEnds a c s → ∃ i, (E n i).IsSame D' := by
  have hsame {J : Phase → Phase →L[ℝ] Phase} (i : ι) {E E' : LinkDisc K p J} (hE : E.HasEnds a c s)
      (hE' : E'.HasEnds a c s) := (hD i).isSame_iff hnd.notMem hE hE' (hshape.imp (· i) (· i))
  choose x hx hx' using fun i => exists_tendsto (l := 𝓝 (D i).isDisc.halfMap)
    (P := fun n x => ∃ E : LinkDisc K p (J n), E.HasSameEnds (D i) ∧ E.isDisc.halfMap = x)
      fun U hU => ((hreg i).eventually_exists hnd hJ₀ hJ h hU).mono fun n ⟨E, hE, hEU⟩ =>
        ⟨_, hEU, E, hE, rfl⟩
  suffices key : ∀ᶠ n in atTop, ∃ E : ι → LinkDisc K p (J n), (∀ i, (E i).isDisc.halfMap = x i n) ∧
      (∀ i, (E i).HasEnds a c s) ∧ (∀ i j, (E i).IsSame (E j) → i = j) ∧
        ∀ D' : LinkDisc K p (J n), D'.HasEnds a c s → ∃ i, (E i).IsSame D' by
    obtain ⟨N, hN⟩ := eventually_atTop.1 key
    choose E hE hE' using fun n => hN (n + N) (Nat.le_add_left N n)
    refine ⟨N, E, fun i => ?_, hE'⟩
    simp only [hE]
    exact (hx i).comp (tendsto_add_atTop_nat N)
  have h1 : ∀ᶠ n in atTop, ∀ i j, ∀ E E' : LinkDisc K p (J n), E.HasSameEnds (D i) →
      E'.HasSameEnds (D j) → E.isDisc.halfMap = x i n → E'.isDisc.halfMap = x j n →
        E.IsSame E' → i = j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_contra h1
    obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 h1)
    push Not at h1
    choose E E' hE hE' hEx hEx' hEE' hij using h1
    have hφ' := hφ.tendsto_atTop
    refine hij 0 (hinj i j ((hsame i (hD i) (hD j)).2 (isMoved_of_tendsto hnd (fun n => hJ (φ n))
      hJ₀ (h.comp hφ') (by simp [hdim]) hE (((hx i).comp hφ').congr fun n => (hEx n).symm)
        (((hx j).comp hφ').congr fun n => (hEx' n).symm) fun n => ?_)))
    exact (hsame i (.of_hasSameEnds (hE n) (hD i)) (.of_hasSameEnds (hE' n) (hD j))).1 (hEE' n)
  have h2 : ∀ᶠ n in atTop, ∀ D' : LinkDisc K p (J n), D'.HasEnds a c s →
      ∃ i, HalfMap.IsMoved (Units.posSubgroup ℝ) (x i n) D'.isDisc.halfMap := by
    by_contra h2
    obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop
      ((not_eventually.1 h2).and_eventually (eventually_all.2 hx'))
    push Not at h2
    choose h2 h3 using h2
    choose D' hD' h2 using h2
    obtain ⟨i, ψ, E', hψ, hE', hlim'⟩ := hlim φ hφ D' hD'
    choose E hE hEx using fun n => h3 (ψ n) i
    have hE'' (n) : (E' n).HasEnds a c s := .of_isSame (hE' n) (hD' (ψ n))
    have hψ' := (hφ.comp hψ).tendsto_atTop
    obtain ⟨n, hn⟩ := ((hreg i).eventually_isMoved (hdim i) hnd hJ₀ (fun n => hJ _) (h.comp hψ') hE
      (fun n => (hE'' n).hasSameEnds (hD i)) (((hx i).comp hψ').congr fun n => (hEx n).symm)
        hlim').exists
    rw [hEx] at hn
    exact h2 (ψ n) i ((HalfMap.isMoved_equivalence _).trans hn ((HalfMap.isMoved_equivalence _).symm
      ((hsame i (hD' (ψ n)) (hE'' n)).1 (hE' n))))
  filter_upwards [h1, h2, eventually_all.2 hx'] with n h1 h2 h3
  choose E hE hEx using h3
  refine ⟨E, hEx, fun i => .of_hasSameEnds (hE i) (hD i), fun i j =>
    h1 i j _ _ (hE i) (hE j) (hEx i) (hEx j), fun D' hD' => ?_⟩
  obtain ⟨i, hi⟩ := h2 D' hD'
  exact ⟨i, (hsame i (.of_hasSameEnds (hE i) (hD i)) hD').2 (by rwa [hEx])⟩

/-- **Near discs have the same classes.** -/
theorem eventually_hasClasses (hnd : HasMorseLinkChords K p) (hJ : ∀ n, IsAdmissible (J n))
    (hJ₀ : IsAdmissible J₀) (h : StructureTendsto R J J₀) {S : LinkCoordinates K p}
    {F : LinkChord K p → S.FramedChord}
    (hF : ∀ c, (F c).IsExact ∧ (F c).IsOver (c.cylinder false)) {D : LinkDisc K p J₀}
    {A : Fin (D.arity + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses D.toFun D.puncture (D.framedEnd F) (F D.top) A)
    {E : ∀ n, LinkDisc K p (J n)}
    (hE : ∀ n, (E n).HasEnds D.top D.chord D.isPositive)
    (hlim : Tendsto (fun n => (E n).isDisc.halfMap) atTop (𝓝 D.isDisc.halfMap)) :
    ∀ᶠ n in atTop, ∃ h : (E n).arity + 1 = D.arity + 1,
      S.HasClasses (E n).toFun (E n).puncture ((E n).framedEnd F) (F (E n).top)
        fun j => A (Fin.cast h j) := by
  have key {J : Phase → Phase →L[ℝ] Phase} (E : LinkDisc K p J) :
      S.IsFramedDisc E.toFun E.puncture (E.framedEnd F) (F E.top) :=
    E.isDisc.isFramedDisc (hF _).2 fun i => by
      rw [framedEnd]
      cases E.isPositive i
      exacts [(hF _).2, (hF _).2.reverse]
  have hE' : ∀ n, (E n).HasSameEnds D := hE
  refine (hA.of_tendstoDisc D.puncture_strictMono (key D) (fun n => ?_)
    (tendstoDisc hnd hJ hJ₀ h hE' hlim)).mono fun n hn => ?_
  · refine (iff_cast (P := fun k x c s => S.IsFramedDisc (E n).toFun x
      (fun i => bif s i then (F (c i)).reverse else F (c i)) (F D.top))
        (hE' n).2.choose (hE' n).2.choose_spec).1 ?_
    rw [← (hE' n).1]
    exact key (E n)
  · rw [(hE' n).1]
    exact (iff_cast (P := fun k x c s => ∃ h : k + 1 = D.arity + 1, S.HasClasses (E n).toFun x
      (fun i => bif s i then (F (c i)).reverse else F (c i)) (F D.top) fun j => A (Fin.cast h j))
        (hE' n).2.choose (hE' n).2.choose_spec).2 ⟨rfl, hn⟩

end KnotContact.LinkDisc
