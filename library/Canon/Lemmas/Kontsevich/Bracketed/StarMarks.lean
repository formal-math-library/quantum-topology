/-
Chord diagrams on the short strands of a diagram and one more strand.
-/
import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ChordStack
import Canon.Lemmas.Jacobi.Forest.StarDefs
import Canon.Lemmas.StrandChord.GlueCap
import Canon.Lemmas.StrandChord.GlueJoint
import Canon.Lemmas.StrandChord.GluePull
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Chords from short strands to one more strand

Short strands `ι` are put together to strands `κ`, and one more strand `*` runs beside them. A word
in the short strands stands for chords from them to `*`. Modulo the diagrams with a cycle or with a
component with two legs on `*`, chords to different pieces of `*` may change places, so a part of
the chords to `*` may be moved above or below everything else. Hence they pass the joints of the
short strands, and at a maximum or a minimum those on the two legs cancel.

## Main definitions

* `FiniteTypeFoundations.starPlace`: the places of the short strands and of the pieces of `*`.
* `FiniteTypeFoundations.starValue`: the value of a combination of chord diagrams.
* `FiniteTypeFoundations.starChords`: the chords of a word.

## Main results

* `FiniteTypeFoundations.starValue_eq_of_isJoint`: chords to `*` pass the joints.
* `FiniteTypeFoundations.starValue_eq_zero_of_isCap`, `starValue_eq_zero_of_isCup`: they cancel at a
  maximum and at a minimum.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord StrandChord.Diagram Jacobi Jacobi.Forest

section

variable {A B M : Type*} [Semiring A] [Semiring B] [AddCommMonoid M]

/-- Additive maps that agree on the products of the coefficients of two power series agree on the
coefficients of their products. -/
theorem map_coeff_mul_congr {L : A →+ M} {L' : B →+ M} {f g : PowerSeries A}
    {f' g' : PowerSeries B} (h : ∀ i j, L (PowerSeries.coeff i f * PowerSeries.coeff j g) =
      L' (PowerSeries.coeff i f' * PowerSeries.coeff j g')) (d : ℕ) :
    L (PowerSeries.coeff d (f * g)) = L' (PowerSeries.coeff d (f' * g')) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun q _ => h q.1 q.2

/-- Additive maps that exchange the factors of the products of the coefficients of two power series
exchange the factors of their products. -/
theorem map_coeff_mul_swap {L : A →+ M} {L' : B →+ M} {f g : PowerSeries A}
    {f' g' : PowerSeries B} (h : ∀ i j, L (PowerSeries.coeff i f * PowerSeries.coeff j g) =
      L' (PowerSeries.coeff j g' * PowerSeries.coeff i f')) (d : ℕ) :
    L (PowerSeries.coeff d (f * g)) = L' (PowerSeries.coeff d (g' * f')) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum, map_sum,
    ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun q _ => h q.2 q.1

/-- Power series with commuting coefficients commute. -/
theorem _root_.PowerSeries.commute_of_forall_coeff {f g : PowerSeries A}
    (h : ∀ i j, Commute (PowerSeries.coeff i f) (PowerSeries.coeff j g)) : Commute f g :=
  PowerSeries.ext (map_coeff_mul_swap (L := AddMonoidHom.id A) (L' := AddMonoidHom.id A) h)

end

variable {R : Type*} [CommRing R]

/-- The strand `*` without end points beside a series of chord diagrams. -/
theorem coe_pull_inl {ι : Type*} [DecidableEq ι] [Fintype ι] (x : CompletedChordAlgebra R ι) :
    (CompletedChordAlgebra.pull R (Sum.elim some fun _ => none) x :
        CompletedChordAlgebra R (ι ⊕ Unit)) =
      PowerSeries.map (ChordAlgebra.relabel R
        (Sum.inl_injective : Function.Injective (Sum.inl : ι → ι ⊕ Unit))).toRingHom x.1 := by
  ext d
  exact ChordAlgebra.pull_eq_glue_of_injective (e := Sum.inl) (f := Sum.elim some fun _ => none)
    (by rintro (s | s) i <;> simp [eq_comm]) (PowerSeries.coeff d x.1)

/-- A chord diagram with a chord that has both ends on the strand `*` has a component with two
legs on it. -/
theorem chordsToJacobi_of_mem_starPart {κ : Type} [DecidableEq κ]
    {D : StrandChord.Diagram (κ ⊕ Unit)} {c : Sym2 ((κ ⊕ Unit) × ℕ)} (hc : c ∈ D.chords)
    (h : ∀ z ∈ c, z.1 = .inr ()) :
    chordsToJacobi R (fun _ => false) (ChordAlgebra.of R _ D) ∈
      starPart R (skeletonKinds fun _ : κ ⊕ Unit => false) := by
  rw [chordsToJacobi_of]
  refine of_mem_starPart _ (Or.inr ?_)
  induction c using Sym2.ind with | _ x y
  let l : {z // z ∈ Raw.points D.chords} := ⟨x, Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_left x y⟩⟩
  let l' : {z // z ∈ Raw.points D.chords} := ⟨y, Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_right x y⟩⟩
  have hp : partner l = l' := partner_eq D.isValid_chords hc
  exact ⟨l, l', fun e => partner_ne D.isValid_chords l (hp.trans e.symm),
    (mem_sortByHeight _).mpr (h x (Sym2.mem_mk_left x y)),
    (mem_sortByHeight _).mpr (h y (Sym2.mem_mk_right x y)),
    .single ⟨.inr l, rfl, congrArg Sum.inr hp⟩⟩

/-- A chord of a diagram stays one when diagrams are stacked on it and it is stacked on others. -/
theorem exists_mem_chords_mul {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (D E : StrandChord.Diagram ι) :
    ∃ c ∈ (D * chord a b * E).chords, ∀ z ∈ c, z.1 = a ∨ z.1 = b := by
  refine ⟨s((a, 0 + E.count a), (b, 0 + E.count b)), ?_, fun z hz => ?_⟩
  · rw [chords_mul, chords_mul, chords_chord hab]
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s((a, 0), (b, 0)),
      Finset.mem_union_left _ (Finset.mem_singleton_self _), rfl⟩)
  · rcases Sym2.mem_iff.mp hz with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]

/-- A chord of a diagram gives a chord of the glued diagram. -/
theorem exists_mem_chords_glue {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {p : ι → κ × ℕ}
    (hp : Function.Injective p) (r : ι → Bool) {D : StrandChord.Diagram ι} {c : Sym2 (ι × ℕ)}
    (hc : c ∈ D.chords) : ∃ c' ∈ (D.glue p r).chords, ∀ z ∈ c', ∃ w ∈ c, z.1 = (p w.1).1 := by
  have h : Set.InjOn (gluePt p r (2 * D.degree)) (Raw.points D.chords : Set (ι × ℕ)) :=
    fun _ hx _ hy hxy =>
      gluePt_injOn hp r (D.snd_lt_two_mul_degree hx) (D.snd_lt_two_mul_degree hy) hxy
  have e := chords_ofRaw_of_isValid (D.isValid_chords.image h)
  refine ⟨_, e.symm ▸ Raw.mem_normalize.mpr ⟨_, Finset.mem_image_of_mem _ hc, rfl⟩, fun z hz => ?_⟩
  rw [Sym2.mem_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rw [Sym2.mem_map] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  exact ⟨w, hw, rfl⟩

section

variable {ι κ P : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq P]

/-- The places of the strands and of the pieces `P` of one more strand `*`. -/
def starPlace (p : ι → κ × ℕ) (f : P → ℕ) : ι ⊕ P → (κ ⊕ Unit) × ℕ :=
  Sum.elim (fun s => (.inl (p s).1, (p s).2)) fun k => (.inr (), f k)

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq P] in
/-- Different strands and pieces of `*` have different places. -/
theorem starPlace_injective {p : ι → κ × ℕ} (hp : Function.Injective p) {f : P → ℕ}
    (hf : Function.Injective f) : Function.Injective (starPlace p f) := by
  refine Sum.elim_injective.mpr ⟨fun a b h => hp ?_, fun a b h => ?_, fun a b => by simp⟩
  · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 h.2
  · simp only [Prod.mk.injEq, true_and] at h
    exact hf h

variable (R) in
/-- A combination of chord diagrams on the strands and the pieces of `*`, put together, modulo the
diagrams with a cycle or with a component with two legs on `*`. -/
def starValue (p : ι → κ × ℕ) (r : ι → Bool) (f : P → ℕ) :
    ChordAlgebra R (ι ⊕ P) →ₗ[R]
      TangleSpace R (skeletonKinds fun _ : κ ⊕ Unit => false) ⧸
        starPart R (skeletonKinds fun _ : κ ⊕ Unit => false) :=
  (Submodule.mkQ _).comp ((chordsToJacobi R fun _ => false).comp
    (ChordAlgebra.glue R (starPlace p f) (Sum.elim r fun _ => true)))

variable (R) in
/-- A word in the strands as a stack of chords to the piece `k` of `*`, the first letter on top. -/
def starChords (ι : Type) [DecidableEq ι] (k : P) :
    FreeAlgebra R ι →ₐ[R] ChordAlgebra R (ι ⊕ P) :=
  FreeAlgebra.lift R fun s => .of R _ (chord (.inl s) (.inr k))

variable {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool) {f : P → ℕ}
  (hf : Function.Injective f)
include hp hf

/-- A chord between two pieces of `*` makes every product vanish. -/
theorem starValue_mul_chord_mul {k l : P} (hkl : k ≠ l) (x y : ChordAlgebra R (ι ⊕ P)) :
    starValue R p r f (x * ChordAlgebra.of R _ (chord (.inr k) (.inr l)) * y) = 0 := by
  have hne : (Sum.inr k : ι ⊕ P) ≠ .inr l := fun h => hkl (Sum.inr_injective h)
  have hP := starPlace_injective hp hf
  induction ChordAlgebra.mem_supportedOn_univ x, ChordAlgebra.mem_supportedOn_univ y using
    Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨D, -, rfl⟩ := hx
    obtain ⟨E, -, rfl⟩ := hy
    rw [← map_mul, ← map_mul, starValue, LinearMap.comp_apply, LinearMap.comp_apply,
      ChordAlgebra.glue_of R hP, map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine zsmul_mem ?_ _
    obtain ⟨c, hc, h⟩ := exists_mem_chords_mul hne D E
    obtain ⟨c', hc', h'⟩ := exists_mem_chords_glue hP (Sum.elim r fun _ => true) hc
    refine chordsToJacobi_of_mem_starPart hc' fun z hz => ?_
    obtain ⟨w, hw, e⟩ := h' z hz
    rcases h w hw with hw | hw <;> rw [e, hw] <;> rfl
  | zero_left y hy => simp
  | zero_right x hx => simp
  | add_left x y z _ _ _ h1 h2 => rw [add_mul, add_mul, map_add, h1, h2, add_zero]
  | add_right x y z _ _ _ h1 h2 => rw [mul_add, map_add, h1, h2, add_zero]
  | smul_left c x y _ _ h1 => rw [smul_mul_assoc, smul_mul_assoc, map_smul, h1, smul_zero]
  | smul_right c x y _ _ h1 => rw [mul_smul_comm, map_smul, h1, smul_zero]

/-- Chords to different pieces of `*` may change places. -/
theorem starValue_mul_mul_mul {k l : P} (hkl : k ≠ l) (a b : FreeAlgebra R ι)
    (x y : ChordAlgebra R (ι ⊕ P)) :
    starValue R p r f (x * (starChords R ι k a * starChords R ι l b) * y) =
      starValue R p r f (x * (starChords R ι l b * starChords R ι k a) * y) := by
  let J : TwoSidedIdeal (ChordAlgebra R (ι ⊕ P)) :=
    .mk' {z | ∀ x y, starValue R p r f (x * z * y) = 0} (fun x y => by simp)
      (fun hx hy p q => by rw [mul_add, add_mul, map_add, hx, hy, add_zero])
      (fun hx p q => by rw [mul_neg, neg_mul, map_neg, hx, neg_zero])
      (fun {x y} hy p q => by rw [← mul_assoc, hy])
      (fun {x y} hx p q => by rw [← mul_assoc, mul_assoc, hx])
  -- the classes of the chords commute, by the four-term relation with the chord of the two pieces
  let q := J.ringCon.mk'
  have hne : (Sum.inr k : ι ⊕ P) ≠ .inr l := fun h => hkl (Sum.inr_injective h)
  have h0 : q (.of R _ (chord (.inr k) (.inr l))) = 0 :=
    (RingCon.eq _).mpr ((TwoSidedIdeal.mem_iff _ _).mp
      ((TwoSidedIdeal.mem_mk' ..).mpr (starValue_mul_chord_mul hp r hf hkl)))
  have h1 : ∀ s t : ι, Commute (q (.of R _ (chord (.inl s) (.inr k))))
      (q (.of R _ (chord (.inl t) (.inr l)))) := by
    intro s t
    rcases eq_or_ne s t with rfl | hst
    · have h4 := congrArg q (ChordAlgebra.of_chord_mul_add (R := R) (i := (Sum.inr k : ι ⊕ P))
        (j := .inl s) (k := .inr l) Sum.inr_ne_inl hne Sum.inl_ne_inr)
      rw [map_mul, map_mul, map_add, h0, zero_add, chord_comm Sum.inr_ne_inl] at h4
      exact h4
    · exact Commute.map (ChordAlgebra.of_chord_mul_comm Sum.inl_ne_inr Sum.inl_ne_inr
        (Sum.inl_injective.ne hst) Sum.inl_ne_inr Sum.inr_ne_inl hne) q
  have h2 : Commute (q (starChords R ι k a)) (q (starChords R ι l b)) := by
    induction a using FreeAlgebra.induction with
    | grade0 c => rw [AlgHom.commutes]; exact (Algebra.commute_algebraMap_left c _).map q
    | grade1 s =>
      induction b using FreeAlgebra.induction with
      | grade0 c => rw [AlgHom.commutes]; exact (Algebra.commute_algebraMap_right c _).map q
      | grade1 t => simpa only [starChords, FreeAlgebra.lift_ι_apply] using h1 s t
      | mul b c hb hc => rw [map_mul, map_mul]; exact hb.mul_right hc
      | add b c hb hc => rw [map_add, map_add]; exact hb.add_right hc
    | mul a c ha hc => rw [map_mul, map_mul]; exact ha.mul_left hc
    | add a c ha hc => rw [map_add, map_add]; exact ha.add_left hc
  have h3 : starChords R ι k a * starChords R ι l b -
      starChords R ι l b * starChords R ι k a ∈ J :=
    (TwoSidedIdeal.rel_iff ..).mp ((RingCon.eq _).mp
      ((map_mul q _ _).trans (h2.eq.trans (map_mul q _ _).symm)))
  have := (TwoSidedIdeal.mem_mk' ..).mp h3 x y
  rwa [mul_sub, sub_mul, map_sub, sub_eq_zero] at this

end

section

variable {ι κ P : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq P]

omit [DecidableEq ι] [DecidableEq P] in
/-- Strands renamed one-to-one beside one piece of `*`. -/
theorem injective_sumMap {ι₀ : Type} {e : ι₀ → ι} (he : Function.Injective e) (k : P) :
    Function.Injective (Sum.map e (fun _ => k) : ι₀ ⊕ Unit → ι ⊕ P) :=
  he.sumMap fun _ _ _ => rfl

/-- The chords of a word in renamed strands. -/
theorem starChords_lift {ι₀ : Type} [DecidableEq ι₀] {e : ι₀ → ι} (he : Function.Injective e)
    (k : P) (a : FreeAlgebra R ι₀) :
    starChords R ι k (FreeAlgebra.lift R (fun i => FreeAlgebra.ι R (e i)) a) =
      ChordAlgebra.relabel R (injective_sumMap he k) (starChords R ι₀ () a) := by
  have h : (starChords R ι k).comp (FreeAlgebra.lift R fun i => FreeAlgebra.ι R (e i)) =
      (ChordAlgebra.relabel R (injective_sumMap he k)).comp (starChords R ι₀ ()) := by
    refine FreeAlgebra.hom_ext (funext fun s => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, starChords, FreeAlgebra.lift_ι_apply]
    exact (ChordAlgebra.relabel_of_chord (injective_sumMap he k) Sum.inl_ne_inr).symm
  exact DFunLike.congr_fun h a

/-- The chords to one piece of `*` are the chords to `*`, moved to the piece. -/
theorem starChords_eq_relabel (k : P) (a : FreeAlgebra R ι) :
    starChords R ι k a =
      ChordAlgebra.relabel R (injective_sumMap Function.injective_id k) (starChords R ι () a) := by
  have h : FreeAlgebra.lift R (fun i : ι => FreeAlgebra.ι R (id i)) = AlgHom.id R _ :=
    FreeAlgebra.hom_ext (funext fun i => FreeAlgebra.lift_ι_apply _ i)
  rw [← starChords_lift Function.injective_id, h]
  rfl

/-- The chords to one piece of `*` have no end points on the other pieces. -/
theorem starChords_mem_supportedOn (k : P) (a : FreeAlgebra R ι) :
    starChords R ι k a ∈ ChordAlgebra.supportedOn R {s | ∀ l, s = .inr l → l = k} := by
  rw [starChords_eq_relabel]
  refine ChordAlgebra.supportedOn_mono ?_
    (ChordAlgebra.relabel_mem_supportedOn _ (ChordAlgebra.mem_supportedOn_univ _))
  rintro _ ⟨s | s, -, rfl⟩ l hl
  · cases hl
  · exact (Sum.inr_injective hl).symm

/-- A chord diagram beside the pieces of `*` has no end points on them. -/
theorem relabel_inl_mem_supportedOn (v : ChordAlgebra R ι) :
    ChordAlgebra.relabel R (Sum.inl_injective : Function.Injective (Sum.inl : ι → ι ⊕ P)) v ∈
      ChordAlgebra.supportedOn R (Set.range Sum.inl) := by
  refine ChordAlgebra.supportedOn_mono ?_
    (ChordAlgebra.relabel_mem_supportedOn _ (ChordAlgebra.mem_supportedOn_univ _))
  rintro _ ⟨s, -, rfl⟩
  exact ⟨s, rfl⟩

/-- **Three pieces of `*`.**  The strand `*` may be cut into three pieces between the chords to
it. -/
theorem starValue_three {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    (a b c : FreeAlgebra R ι) (v : ChordAlgebra R ι) :
    starValue R p r (fun _ : Unit => 0) (starChords R ι () a * starChords R ι () b *
        starChords R ι () c * ChordAlgebra.relabel R Sum.inl_injective v) =
      starValue R p r (Fin.val : Fin 3 → ℕ) (starChords R ι 0 a * starChords R ι 1 b *
        starChords R ι 2 c * ChordAlgebra.relabel R Sum.inl_injective v) := by
  let q : ι ⊕ Fin 3 → (ι ⊕ Unit) × ℕ :=
    Sum.elim (fun s => (.inl s, 0)) fun k => (.inr (), 2 - k)
  have hq : Function.Injective q := by
    refine Sum.elim_injective.mpr ⟨fun a b h => ?_, fun a b h => ?_, fun a b => by simp⟩
    · simpa using h
    · simp only [Prod.mk.injEq, true_and] at h
      omega
  have h1 : ∀ (k : Fin 3) (a : FreeAlgebra R ι),
      ChordAlgebra.glue R q (fun _ => false) (starChords R ι k a) = starChords R ι () a := by
    intro k a
    rw [starChords_eq_relabel]
    refine (ChordAlgebra.glue_relabel (injective_sumMap Function.injective_id k) hq _ _).trans ?_
    have e : (fun i => q (Sum.map id (fun _ : Unit => k) i)) =
        fun i : ι ⊕ Unit => (i, Sum.elim (fun _ => 0) (fun _ => 2 - (k : ℕ)) i) := by
      funext i
      rcases i with i | i <;> rfl
    rw [e]
    exact ChordAlgebra.glue_self R _ _
  have h2 : ChordAlgebra.glue R q (fun _ => false) (ChordAlgebra.relabel R Sum.inl_injective v) =
      ChordAlgebra.relabel R Sum.inl_injective v :=
    ChordAlgebra.glue_relabel Sum.inl_injective hq _ _
  have h3 : ChordAlgebra.glue R q (fun _ => false) (starChords R ι 0 a * starChords R ι 1 b *
      starChords R ι 2 c * ChordAlgebra.relabel R Sum.inl_injective v) =
      starChords R ι () a * starChords R ι () b * starChords R ι () c *
        ChordAlgebra.relabel R Sum.inl_injective v := by
    have s0 := starChords_mem_supportedOn (0 : Fin 3) a
    have s1 := starChords_mem_supportedOn (1 : Fin 3) b
    have s2 := starChords_mem_supportedOn (2 : Fin 3) c
    have s3 : starChords R ι 0 a * starChords R ι 1 b ∈
        ChordAlgebra.supportedOn R {s : ι ⊕ Fin 3 | ∀ l, s = .inr l → l ≤ 1} := by
      refine ChordAlgebra.mul_mem_supportedOn (ChordAlgebra.supportedOn_mono ?_ s0)
        (ChordAlgebra.supportedOn_mono ?_ s1)
      · exact fun s (hs : ∀ l, s = .inr l → l = 0) l hl => (hs l hl).le.trans (by decide)
      · exact fun s (hs : ∀ l, s = .inr l → l = 1) l hl => (hs l hl).le
    rw [ChordAlgebra.glue_mul_of_supportedOn hq ?_ (ChordAlgebra.mem_supportedOn_univ _)
      (relabel_inl_mem_supportedOn v), h2, ChordAlgebra.glue_mul_of_supportedOn hq ?_ s3 s2, h1,
      ChordAlgebra.glue_mul_of_supportedOn hq ?_ s0 s1, h1, h1]
    · rintro (s | k) hs (t | l) ht h
      · exact Or.inr ⟨congrArg Sum.inl (by simpa [q] using h), rfl⟩
      · simp [q] at h
      · simp [q] at h
      · obtain rfl := hs k rfl
        obtain rfl := ht l rfl
        exact Or.inl (by simp [q])
    · rintro (s | k) hs (t | l) ht h
      · exact Or.inr ⟨congrArg Sum.inl (by simpa [q] using h), rfl⟩
      · simp [q] at h
      · simp [q] at h
      · have := hs k rfl
        obtain rfl := ht l rfl
        left
        simp only [q, Sum.elim_inr]
        omega
    · rintro (s | k) - _ ⟨t, rfl⟩ h
      · exact Or.inr ⟨congrArg Sum.inl (by simpa [q] using h), rfl⟩
      · simp [q] at h
  rw [← h3]
  refine congrArg (fun z => Submodule.mkQ _ (chordsToJacobi R (fun _ => false) z))
    (ChordAlgebra.glue_glue R hq (starPlace_injective hp fun _ _ _ => rfl) _ _
      (starPlace_injective hp Fin.val_injective) ?_ ?_ ?_ _)
  · rintro (s | k) <;> rfl
  · rintro (s | k) (t | l) h hlt
    · exact Or.inl hlt
    · simp [starPlace] at h
    · simp [starPlace] at h
    · refine Or.inr ⟨rfl, ?_⟩
      simp only [starPlace, q, Sum.elim_inr, if_true] at hlt ⊢
      omega
  · rintro (s | k) <;> simp [q]

/-- The strand `*` may be cut into three pieces between series of chords to it. -/
theorem starValue_coeff_three {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    (f g h : PowerSeries (FreeAlgebra R ι)) (V : PowerSeries (ChordAlgebra R ι)) (d : ℕ) :
    starValue R p r (fun _ : Unit => 0) (PowerSeries.coeff d
        (PowerSeries.map (starChords R ι ()).toRingHom (f * g * h) *
          PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V)) =
      starValue R p r (Fin.val : Fin 3 → ℕ) (PowerSeries.coeff d
        (PowerSeries.map (starChords R ι 0).toRingHom f *
          PowerSeries.map (starChords R ι 1).toRingHom g *
          PowerSeries.map (starChords R ι 2).toRingHom h *
          PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V)) := by
  let L := (starValue R p r (fun _ : Unit => 0)).toAddMonoidHom
  let L' := (starValue R p r (Fin.val : Fin 3 → ℕ)).toAddMonoidHom
  rw [map_mul (PowerSeries.map _), map_mul (PowerSeries.map _)]
  refine map_coeff_mul_congr (L := L) (L' := L') (fun i j => ?_) d
  refine map_coeff_mul_congr (L := L.comp (AddMonoidHom.mulRight _))
    (L' := L'.comp (AddMonoidHom.mulRight _)) (fun i' j' => ?_) i
  refine map_coeff_mul_congr
    (L := (L.comp (AddMonoidHom.mulRight _)).comp (AddMonoidHom.mulRight _))
    (L' := (L'.comp (AddMonoidHom.mulRight _)).comp (AddMonoidHom.mulRight _)) (fun _ _ => ?_) i'
  exact starValue_three hp r _ _ _ _

/-- Series of chords to different pieces of `*` may change places. -/
theorem starValue_coeff_mul_mul_mul {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    {f : P → ℕ} (hf : Function.Injective f) {k l : P} (hkl : k ≠ l)
    (a b : PowerSeries (FreeAlgebra R ι)) (x y : PowerSeries (ChordAlgebra R (ι ⊕ P))) (d : ℕ) :
    starValue R p r f (PowerSeries.coeff d (x * (PowerSeries.map (starChords R ι k).toRingHom a *
        PowerSeries.map (starChords R ι l).toRingHom b) * y)) =
      starValue R p r f (PowerSeries.coeff d (x * (PowerSeries.map (starChords R ι l).toRingHom b *
        PowerSeries.map (starChords R ι k).toRingHom a) * y)) := by
  let L := (starValue R p r f).toAddMonoidHom
  refine map_coeff_mul_congr (L := L) (L' := L) (fun i j => ?_) d
  refine map_coeff_mul_congr (L := L.comp (AddMonoidHom.mulRight _))
    (L' := L.comp (AddMonoidHom.mulRight _)) (fun i' j' => ?_) i
  refine map_coeff_mul_swap
    (L := (L.comp (AddMonoidHom.mulRight _)).comp (AddMonoidHom.mulLeft _))
    (L' := (L.comp (AddMonoidHom.mulRight _)).comp (AddMonoidHom.mulLeft _)) (fun _ _ => ?_) j'
  exact starValue_mul_mul_mul hp r hf hkl _ _ _ _

/-- The coefficients of a product are supported where those of the factors are. -/
theorem coeff_mul_mem_supportedOn {S : Set ι} {f g : PowerSeries (ChordAlgebra R ι)}
    (hf : ∀ i, PowerSeries.coeff i f ∈ ChordAlgebra.supportedOn R S)
    (hg : ∀ i, PowerSeries.coeff i g ∈ ChordAlgebra.supportedOn R S) (i : ℕ) :
    PowerSeries.coeff i (f * g) ∈ ChordAlgebra.supportedOn R S := by
  rw [PowerSeries.coeff_mul]
  exact Submodule.sum_mem _ fun q _ => ChordAlgebra.mul_mem_supportedOn (hf q.1) (hg q.2)

section pass

variable {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
  (V : PowerSeries (ChordAlgebra R ι)) (g₁ g₂ f : PowerSeries (FreeAlgebra R ι)) (d : ℕ)
include hp

/-- A factor of a series of chords to `*` may be put on a piece of `*` of its own, above the other
factors. -/
theorem starValue_eq_above :
    starValue R p r (fun _ : Unit => 0) (PowerSeries.coeff d
        (PowerSeries.map (starChords R ι ()).toRingHom (g₁ * f * g₂) *
          PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V)) =
      starValue R p r (Fin.val : Fin 3 → ℕ) (PowerSeries.coeff d
        (PowerSeries.map (starChords R ι 1).toRingHom f *
          (PowerSeries.map (starChords R ι 0).toRingHom g₁ *
            PowerSeries.map (starChords R ι 2).toRingHom g₂ *
            PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V))) := by
  have h := starValue_coeff_mul_mul_mul hp r (Fin.val_injective : Function.Injective
    (Fin.val : Fin 3 → ℕ)) (k := 0) (l := 1) (by decide) g₁ f 1
    (PowerSeries.map (starChords R ι 2).toRingHom g₂ *
      PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V) d
  rw [starValue_coeff_three hp]
  simpa only [one_mul, mul_assoc] using h

variable {V f} in
/-- A factor of a series of chords to `*` that passes the series `V` may be put on a piece of `*` of
its own, below everything else. -/
theorem starValue_eq_below {f' : PowerSeries (FreeAlgebra R ι)}
    (hV : PowerSeries.map (starChords R ι ()).toRingHom f *
        PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V =
      PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V *
        PowerSeries.map (starChords R ι ()).toRingHom f') :
    starValue R p r (fun _ : Unit => 0) (PowerSeries.coeff d
        (PowerSeries.map (starChords R ι ()).toRingHom (g₁ * f * g₂) *
          PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V)) =
      starValue R p r (Fin.val : Fin 3 → ℕ) (PowerSeries.coeff d
        ((PowerSeries.map (starChords R ι 0).toRingHom g₁ *
            PowerSeries.map (starChords R ι 2).toRingHom g₂ *
            PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V) *
          PowerSeries.map (starChords R ι 1).toRingHom f')) := by
  have hρ : ∀ a, PowerSeries.map (ChordAlgebra.relabel R
      (injective_sumMap Function.injective_id (1 : Fin 3))).toRingHom
        (PowerSeries.map (starChords R ι ()).toRingHom a) =
      PowerSeries.map (starChords R ι (1 : Fin 3)).toRingHom a := fun a =>
    PowerSeries.ext fun n => by
      simp only [PowerSeries.coeff_map]
      exact (starChords_eq_relabel _ _).symm
  have hρ' : PowerSeries.map (ChordAlgebra.relabel R
      (injective_sumMap Function.injective_id (1 : Fin 3))).toRingHom (PowerSeries.map
        (ChordAlgebra.relabel R
          (Sum.inl_injective : Function.Injective (Sum.inl : ι → ι ⊕ Unit))).toRingHom V) =
      PowerSeries.map (ChordAlgebra.relabel R
        (Sum.inl_injective : Function.Injective (Sum.inl : ι → ι ⊕ Fin 3))).toRingHom V :=
    PowerSeries.ext fun n => by
      simp only [PowerSeries.coeff_map]
      exact ChordAlgebra.relabel_relabel _ _ _
  have h := congrArg (PowerSeries.map (ChordAlgebra.relabel R
    (injective_sumMap Function.injective_id (1 : Fin 3))).toRingHom) hV
  rw [map_mul, map_mul, hρ, hρ, hρ'] at h
  have c := starValue_coeff_mul_mul_mul hp r (Fin.val_injective : Function.Injective
    (Fin.val : Fin 3 → ℕ)) (k := 1) (l := 2) (by decide) f g₂
    (PowerSeries.map (starChords R ι 0).toRingHom g₁)
    (PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V) d
  rw [starValue_coeff_three hp]
  simp only [mul_assoc] at c ⊢
  rw [c, h]

end pass

/-- The series that stand beside a factor on a piece of `*` of its own have no end point on this
piece. -/
theorem coeff_beside_mem_supportedOn (V : PowerSeries (ChordAlgebra R ι))
    (g₁ g₂ : PowerSeries (FreeAlgebra R ι)) (i : ℕ) :
    PowerSeries.coeff i (PowerSeries.map (starChords R ι 0).toRingHom g₁ *
        PowerSeries.map (starChords R ι 2).toRingHom g₂ *
        PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V) ∈
      ChordAlgebra.supportedOn R {s : ι ⊕ Fin 3 | s ≠ .inr 1} := by
  refine coeff_mul_mem_supportedOn (coeff_mul_mem_supportedOn ?_ ?_) ?_ i <;> intro i <;>
    simp only [PowerSeries.coeff_map]
  · refine ChordAlgebra.supportedOn_mono ?_ (starChords_mem_supportedOn (0 : Fin 3) _)
    exact fun s (hs : ∀ l, s = .inr l → l = 0) h => absurd (hs 1 h) (by decide)
  · refine ChordAlgebra.supportedOn_mono ?_ (starChords_mem_supportedOn (2 : Fin 3) _)
    exact fun s (hs : ∀ l, s = .inr l → l = 2) h => absurd (hs 1 h) (by decide)
  · refine ChordAlgebra.supportedOn_mono ?_ (relabel_inl_mem_supportedOn _)
    rintro _ ⟨s, rfl⟩
    exact Sum.inl_ne_inr

/-- **Marks pass the joints.** Let the lower end of the strand `e i` be glued to the upper end of
the strand `e' i` for every `i`. If series `f` and `f'` of words in the strands `e i`, as chords to
`*`, satisfy `f * V = V * f'`, then `f` on the strands `e i` and `f'` on the strands `e' i` have
the same values above `V`, wherever they stand in a series of words. -/
theorem starValue_eq_of_isJoint {ι₀ : Type} [DecidableEq ι₀] {p : ι → κ × ℕ}
    (hp : Function.Injective p) {r : ι → Bool} {e e' : ι₀ → ι} (he : Function.Injective e)
    (he' : Function.Injective e') (h : ∀ i, IsJoint p r (e i) (e' i))
    {V : PowerSeries (ChordAlgebra R ι)} {f f' : PowerSeries (FreeAlgebra R ι₀)}
    (hV : PowerSeries.map (starChords R ι ()).toRingHom (PowerSeries.map
          (FreeAlgebra.lift R fun i => FreeAlgebra.ι R (e i)).toRingHom f) *
        PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V =
      PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V *
        PowerSeries.map (starChords R ι ()).toRingHom (PowerSeries.map
          (FreeAlgebra.lift R fun i => FreeAlgebra.ι R (e i)).toRingHom f'))
    (g₁ g₂ : PowerSeries (FreeAlgebra R ι)) (d : ℕ) :
    starValue R p r (fun _ : Unit => 0) (PowerSeries.coeff d
        (PowerSeries.map (starChords R ι ()).toRingHom (g₁ * PowerSeries.map
          (FreeAlgebra.lift R fun i => FreeAlgebra.ι R (e i)).toRingHom f * g₂) *
        PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V)) =
      starValue R p r (fun _ : Unit => 0) (PowerSeries.coeff d
        (PowerSeries.map (starChords R ι ()).toRingHom (g₁ * PowerSeries.map
          (FreeAlgebra.lift R fun i => FreeAlgebra.ι R (e' i)).toRingHom f' * g₂) *
        PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V)) := by
  rw [starValue_eq_below hp r g₁ g₂ d hV, starValue_eq_above hp]
  let L := (starValue R p r (Fin.val : Fin 3 → ℕ)).toAddMonoidHom
  refine map_coeff_mul_swap (L := L) (L' := L) (fun i j => ?_) d
  simp only [PowerSeries.coeff_map]
  have key := ChordAlgebra.glue_mul_relabel_of_isJoint (R := R)
    (starPlace_injective hp (Fin.val_injective : Function.Injective (Fin.val : Fin 3 → ℕ)))
    (r := Sum.elim r fun _ => true)
    (injective_sumMap he (1 : Fin 3)) (injective_sumMap he' (1 : Fin 3)) ?_
    (starChords R ι₀ () (PowerSeries.coeff j f')) (coeff_beside_mem_supportedOn V g₁ g₂ i)
  · rw [← starChords_lift he, ← starChords_lift he'] at key
    exact congrArg (fun z => Submodule.mkQ _ (chordsToJacobi R (fun _ => false) z)) key
  · rintro (i | i)
    · exact Or.inl ⟨congrArg Sum.inl (h i).fst_eq, (h i).turned_eq, (h i).snd_eq⟩
    · exact Or.inr ⟨rfl, fun h => h rfl⟩

section turn

variable [Fintype ι] {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool} {u y : ι}

/-- The cabling of one chord along two strands and a piece of `*`. -/
def legPair (u y : ι) (s : ι ⊕ Fin 3) : Option (Fin 2) :=
  s.elim (fun s => if s = u ∨ s = y then some 0 else none) fun k => if k = 1 then some 1 else none

/-- The chord cabled along them is the sum of the chords from the two strands to the piece. -/
theorem pull_legPair (h : u ≠ y) :
    ChordAlgebra.pull R (legPair u y) (.of R _ (chord 0 1)) =
      starChords R ι 1 (FreeAlgebra.ι R u + FreeAlgebra.ι R y) := by
  have h0 : Finset.univ.filter (fun s => legPair u y s = some 0) = {.inl u, .inl y} := by
    ext s
    rw [Finset.mem_filter]
    rcases s with s | k
    · by_cases hs : s = u ∨ s = y <;> simp [legPair, hs]
    · by_cases hk : k = 1 <;> simp [legPair, hk]
  have h1 : Finset.univ.filter (fun s => legPair u y s = some 1) = {.inr 1} := by
    ext s
    rw [Finset.mem_filter]
    rcases s with s | k
    · by_cases hs : s = u ∨ s = y <;> simp [legPair, hs]
    · by_cases hk : k = 1 <;> simp [legPair, hk]
  rw [ChordAlgebra.pull_of_chord _ _ (by decide), h0, h1,
    Finset.sum_pair (Sum.inl_injective.ne h), Finset.sum_singleton, Finset.sum_singleton, map_add]
  simp only [starChords, FreeAlgebra.lift_ι_apply]

/-- Without the two strands nothing is left of the cabled chord. -/
theorem pull_legPair_erase :
    ChordAlgebra.pull R (fun s => if s = .inl u ∨ s = .inl y then none else legPair u y s)
      (.of R _ (chord 0 1)) = 0 := by
  rw [ChordAlgebra.pull_of_chord _ _ (by decide)]
  refine Finset.sum_eq_zero fun s hs => ?_
  exfalso
  rw [Finset.mem_filter] at hs
  rcases s with s | k
  · by_cases h : s = u ∨ s = y <;> simp [legPair, h] at hs
  · by_cases h : k = 1 <;> simp [legPair, h] at hs

omit [DecidableEq ι] [Fintype ι] [DecidableEq κ] in
/-- A maximum stays one beside the pieces of `*`. -/
theorem isCap_starPlace (hc : IsCap p r u y) {P : Type} (f : P → ℕ) :
    IsCap (starPlace p f) (Sum.elim r fun _ => true) (.inl u) (.inl y) where
  fst_eq := congrArg Sum.inl hc.fst_eq
  snd_lt := hc.snd_lt
  up := hc.up
  down := hc.down
  between := by
    rintro (s | k) h
    · exact hc.between s (Sum.inl_injective h)
    · cases h

omit [DecidableEq ι] [Fintype ι] [DecidableEq κ] in
/-- A minimum stays one beside the pieces of `*`. -/
theorem isCup_starPlace (hc : IsCup p r u y) {P : Type} (f : P → ℕ) :
    IsCup (starPlace p f) (Sum.elim r fun _ => true) (.inl u) (.inl y) where
  fst_eq := congrArg Sum.inl hc.fst_eq
  snd_lt := hc.snd_lt
  up := hc.up
  down := hc.down
  between := by
    rintro (s | k) h
    · exact hc.between s (Sum.inl_injective h)
    · cases h

include hp

/-- At a maximum the marks on its two legs cancel. -/
theorem starValue_eq_zero_of_isCap (hc : IsCap p r u y) (V : PowerSeries (ChordAlgebra R ι))
    (g₁ g₂ : PowerSeries (FreeAlgebra R ι)) (d : ℕ) :
    starValue R p r (fun _ : Unit => 0) (PowerSeries.coeff d
        (PowerSeries.map (starChords R ι ()).toRingHom (g₁ *
            PowerSeries.C (FreeAlgebra.ι R u + FreeAlgebra.ι R y) * g₂) *
          PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V)) = 0 := by
  have huy : u ≠ y := fun h => by
    have := hc.snd_lt
    rw [h] at this
    exact lt_irrefl _ this
  rw [starValue_eq_above hp, PowerSeries.map_C, PowerSeries.coeff_C_mul]
  change starValue R p r Fin.val (starChords R ι 1 _ * _) = 0
  rw [← pull_legPair huy, starValue, LinearMap.comp_apply, LinearMap.comp_apply,
    ChordAlgebra.glue_pull_mul_of_isCap R (starPlace_injective hp Fin.val_injective)
      (isCap_starPlace hc _) (by simp [legPair]), pull_legPair_erase, zero_mul, map_zero, map_zero,
    map_zero]

/-- At a minimum the marks on its two legs cancel, when they pass the series `V`. -/
theorem starValue_eq_zero_of_isCup (hc : IsCup p r u y) {V : PowerSeries (ChordAlgebra R ι)}
    (hV : PowerSeries.map (starChords R ι ()).toRingHom
          (PowerSeries.C (FreeAlgebra.ι R u + FreeAlgebra.ι R y)) *
        PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V =
      PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V *
        PowerSeries.map (starChords R ι ()).toRingHom
          (PowerSeries.C (FreeAlgebra.ι R u + FreeAlgebra.ι R y)))
    (g₁ g₂ : PowerSeries (FreeAlgebra R ι)) (d : ℕ) :
    starValue R p r (fun _ : Unit => 0) (PowerSeries.coeff d
        (PowerSeries.map (starChords R ι ()).toRingHom (g₁ *
            PowerSeries.C (FreeAlgebra.ι R u + FreeAlgebra.ι R y) * g₂) *
          PowerSeries.map (ChordAlgebra.relabel R Sum.inl_injective).toRingHom V)) = 0 := by
  have huy : u ≠ y := fun h => by
    have := hc.snd_lt
    rw [h] at this
    exact lt_irrefl _ this
  rw [starValue_eq_below hp r g₁ g₂ d hV, PowerSeries.map_C, PowerSeries.coeff_mul_C]
  change starValue R p r Fin.val (_ * starChords R ι 1 _) = 0
  rw [← pull_legPair huy, starValue, LinearMap.comp_apply, LinearMap.comp_apply,
    ChordAlgebra.glue_mul_pull_of_isCup R (starPlace_injective hp Fin.val_injective)
      (isCup_starPlace hc _) (by simp [legPair]), pull_legPair_erase, mul_zero, map_zero, map_zero,
    map_zero]

end turn

end

end FiniteTypeFoundations

end
