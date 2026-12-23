/-
The image of a framed system under a simple reflection at a puncture.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.CornerSystems
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.FanFrames
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.FanReflection
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PunctureCycle
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.WeylGroup

/-!
# A simple reflection at a puncture in the chart

Let `c` be the fan of corners at a puncture `p` without loop, and let `L'` be an image of `L`
under the transposition of `j` and `j + 1` at `p`.  The multiples of the changed flag along the
fan form a sequence whose gaps follow the recurrence with the coordinates on the level `j + 1`,
and which one turn multiplies by a constant.  Where none of them vanishes, the coordinates of `L'`
are those of `L` times the factors of the faces of the fan at each vertex.

## Main definitions and statements

* `GarsideBaxter.DonaldsonThomas.reflectedValue`: the coordinates of the image.
* `GarsideBaxter.DonaldsonThomas.hasInnerCoordinates_reflectedValue`: the coordinates of a system
  with the centre of the fan reflected.
* `GarsideBaxter.DonaldsonThomas.exists_reflection`: the sequence and the image.
-/

open Cluster Surface Matrix FockGoncharov
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u v

variable {K : Type v} [Field K] {m : ℕ}

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {F E : Type*}
  {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}

open Classical in
variable (T) in
/-- The values `x` times, at every vertex, the factors for `r` of the faces of the fan `c` at it. -/
def reflectedValue (c : ℕ → F × Fin 3) (r : ℕ → K) (x : InnerVertex T.side m → K) (N j w : ℕ)
    (v : InnerVertex T.side m) : K :=
  x v * ∏ s ∈ Finset.range N, ∏ q : TriangleVertex m, if v.1 = Quot.mk _ ((c s).1, q) then
    fanFactor r j w s (faceWeight q (c s).2) (faceWeight q ((c s).2 + 1))
      (faceWeight q ((c s).2 + 2)) else 1

open Classical in
/-- The factor of one face at one of its vertices. -/
def faceFactor (c : ℕ → F × Fin 3) (r : ℕ → K) (N j w : ℕ) (f : F) (q : TriangleVertex m) : K :=
  ∏ s ∈ Finset.range N, if (c s).1 = f then
    fanFactor r j w s (faceWeight q (c s).2) (faceWeight q ((c s).2 + 1))
      (faceWeight q ((c s).2 + 2)) else 1

variable {c : ℕ → F × Fin 3} {N j w : ℕ} {r : ℕ → K} {x : InnerVertex T.side m → K}
  {v : InnerVertex T.side m} {f g : F} {q q' : TriangleVertex m}

/-- A face off the fan has no factor. -/
theorem faceFactor_eq_one (h : ∀ s < N, (c s).1 ≠ f) : faceFactor c r N j w f q = 1 :=
  Finset.prod_eq_one fun s hs => by rw [if_neg (h s (Finset.mem_range.1 hs))]

/-- The factor of a face of the fan. -/
theorem faceFactor_eq (hN : 0 < N) (hper : ∀ s, c (s + N) = c s)
    (hinj : Set.InjOn (fun s => (c s).1) (Set.Iio N)) {a₀ : K} (ha : a₀ ≠ 0)
    (hr : ∀ n, r (n + N * w) = a₀ * r n) (s : ℕ) (q : TriangleVertex m) :
    faceFactor c r N j w (c s).1 q = fanFactor r j w s (faceWeight q (c s).2)
      (faceWeight q ((c s).2 + 1)) (faceWeight q ((c s).2 + 2)) := by
  have hfac : Function.Periodic (fun s => fanFactor r j w s (faceWeight q (c s).2)
      (faceWeight q ((c s).2 + 1)) (faceWeight q ((c s).2 + 2))) N := fun s => by
    simp only [hper, fanFactor_add_period ha hr]
  have hc : c (s % N) = c s := Function.Periodic.map_mod_nat (f := c) hper s
  rw [← hfac.map_mod_nat s, faceFactor, Finset.prod_eq_single (s % N) (fun t ht hne => ?_)
    (fun h => absurd (Finset.mem_range.2 (Nat.mod_lt s hN)) h), if_pos (by rw [hc])]
  exact if_neg fun h => hne (hinj (Finset.mem_range.1 ht) (Nat.mod_lt s hN) (by simpa [hc] using h))

/-- The value at a vertex inside a face. -/
theorem reflectedValue_eq_of_interior (hv : v.1 = Quot.mk _ (f, q))
    (hq : ∀ i, faceWeight q i ≠ 0) :
    reflectedValue T c r x N j w v = x v * faceFactor c r N j w f q := by
  classical
  have key : ∀ g q₁, v.1 = Quot.mk _ (g, q₁) ↔ g = f ∧ q₁ = q := fun g q₁ => by
    rw [hv, mk_eq_mk_iff]
    refine ⟨fun h => ?_, fun h => .inl (by rw [h.1, h.2])⟩
    rcases h with h | ⟨k, -, -, -, hk, -⟩
    · exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
    · exact absurd hk (hq _)
  simp only [reflectedValue, faceFactor, key, ite_and]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  split_ifs with h <;> simp

/-- The value at a vertex of two faces. -/
theorem reflectedValue_eq_of_glued (hv : v.1 = Quot.mk _ (f, q))
    (h : VertexGlued T.side m (f, q) (g, q')) :
    reflectedValue T c r x N j w v =
      x v * (faceFactor c r N j w f q * faceFactor c r N j w g q') := by
  classical
  have hne : (f, q) ≠ (g, q') := fun e => by
    obtain ⟨k, l, hne, -, hk, hl, -⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact hne (Prod.ext rfl (add_right_cancel (eq_of_faceWeight_eq_zero hk hl)))
  have key : ∀ g₁ q₁, v.1 = Quot.mk _ (g₁, q₁) ↔
      (g₁ = f ∧ q₁ = q) ∨ (g₁ = g ∧ q₁ = q') := fun g₁ q₁ => by
    rw [hv, mk_eq_mk_iff]
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · rcases h' with h' | h'
      · exact .inl ⟨(congrArg Prod.fst h').symm, (congrArg Prod.snd h').symm⟩
      · exact .inr (Prod.ext_iff.1 (eq_of_vertexGlued h' h))
    · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl rfl, .inr h]
  simp only [reflectedValue, faceFactor, key, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rcases eq_or_ne (c s).1 f with hf | hf <;> rcases eq_or_ne (c s).1 g with hg | hg
  · obtain rfl : f = g := hf.symm.trans hg
    have hqq : q ≠ q' := fun e => hne (by rw [e])
    rw [if_pos hf]
    refine (Fintype.prod_eq_mul q q' hqq fun q₁ hq₁ => ?_).trans ?_
    · simp [hq₁.1, hq₁.2]
    · simp [hf, hqq.symm]
  · have hfg : f ≠ g := fun e => hg (hf.trans e)
    simp [hf, hfg]
  · have hfg : g ≠ f := fun e => hf (hg.trans e)
    simp [hg, hfg]
  · simp [hf, hg]

section Fan

variable [T2Space M] {L L' : FramedLocalSystem K m P} {G G' : F → Fin 3 → Flag K m}
  (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
  (hG' : ∀ f i, IsCornerFlag T L' f i triangleCentre (G' f i))
  (hmate : ∀ s, T.IsMate ((c s).1, (c s).2 + 2) (c (s + 1)))
  {A A' : GL (Fin m) K} {R : ℕ → GL (Fin m) K} {t : K}
  (hA : (A : Flag K m) = sideTriple G (c 0) 0) (hA' : (A' : Flag K m) = sideTriple G' (c 0) 0)
  (hR : ∀ s, (R s : Flag K m) = fanTransport T L c s • sideTriple G (c s) 1)
  (hR' : ∀ s, (R s : Flag K m) = fanTransport T L' c s • sideTriple G' (c s) 1)
  (hA't : (A' : Matrix (Fin m) (Fin m) K) = reflectFrame (A : Matrix (Fin m) (Fin m) K) j t)
  (hjw : j + w + 1 = m) (hw0 : 0 < w)
  (hx : HasInnerCoordinates T L x)

include hG hmate hA hR hx hjw in
/-- The multiples follow the recurrence of the coordinates on the level of the changed member. -/
theorem fanRatio_recurrence (s n : ℕ) (hv : v.1 = Quot.mk _ ((c s).1, q))
    (hqa : faceWeight q (c s).2 = j + 1) (hqb : faceWeight q ((c s).2 + 1) ≠ 0)
    (hn : s * w + faceWeight q ((c s).2 + 2) = n + 1) :
    fanRatio (A : Matrix (Fin m) (Fin m) K) (fun s => R s) j t n -
        fanRatio (A : Matrix (Fin m) (Fin m) K) (fun s => R s) j t (n + 1) =
      x v * (fanRatio (A : Matrix (Fin m) (Fin m) K) (fun s => R s) j t (n + 1) -
        fanRatio (A : Matrix (Fin m) (Fin m) K) (fun s => R s) j t (n + 2)) := by
  obtain ⟨hvx, -⟩ := (hasInnerCoordinates_iff_edgeCoordinate hG).1 hx
  have hgen := isGenericFrames_fan hG hmate hA hR fun f => (hvx f).1
  have hsum := sum_faceWeight q (c s).2
  rcases Nat.eq_zero_or_pos (faceWeight q ((c s).2 + 2)) with hz | hz
  · obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by
      rcases s with _ | s
      · simp [hz] at hn
      · omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    obtain rfl : n = s * (k + 1) + k := by
      rw [show (s + 1) * (k + 1) = s * (k + 1) + k + 1 by ring, hz] at hn
      omega
    rw [eq_frameEdgeFraction_fan hG hmate hA hR hx s hv hz, hqa,
      show faceWeight q ((c (s + 1)).2 + 1) = k + 1 by omega,
      show s * (k + 1) + k + 1 = (s + 1) * (k + 1) by ring,
      show s * (k + 1) + k + 2 = (s + 1) * (k + 1) + 1 by ring]
    exact fanRatio_gap_edge hgen (show j + k + 2 = m by omega) s
  · obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hqb
    obtain ⟨cc, hc⟩ : ∃ cc, faceWeight q ((c s).2 + 2) = cc + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hz).symm⟩
    obtain rfl : n = s * w + cc := by omega
    have hpos : ∀ i, faceWeight q i ≠ 0 := fun i => by
      obtain ⟨d, rfl⟩ : ∃ d, i = (c s).2 + d := ⟨i - (c s).2, (add_sub_cancel _ _).symm⟩
      fin_cases d <;> simp [hqa, hqb, hz.ne']
    rw [eq_frameVertexRatio_fan hG hmate hA hR hx s hv hpos, hqa, hb, hc]
    exact fanRatio_gap_vertex hgen hjw s (by omega)

variable (hr : ∀ n, fanRatio (A : Matrix (Fin m) (Fin m) K) (fun s => R s) j t n ≠ 0)

include hG hG' hmate hA hA' hR hR' hA't hjw hw0 hx hr in
/-- The faces of the fan stay generic when no multiple vanishes. -/
theorem isGenericTriple_reflect (s : ℕ) : IsGenericTriple (G' (c s).1) := by
  obtain ⟨hvx, -⟩ := (hasInnerCoordinates_iff_edgeCoordinate hG).1 hx
  have h := isGenericFrames_fan_reflect (isGenericFrames_fan hG hmate hA hR fun f => (hvx f).1)
    hjw hw0 hr s
  rw [← hA't] at h
  have h' : IsGenericTriple fun i => fanTransport T L' c s • sideTriple G' (c s) i := by
    rw [fanTriple_eq hG' hmate hA' hR' s, ← isGenericFrames_iff]
    convert h using 1
    funext i
    fin_cases i <;> rfl
  have h'' := (isGenericTriple_smul h' (fanTransport T L' c s)⁻¹).rotate (-(c s).2)
  simpa [sideTriple, ← add_assoc] using h''

include hG hG' hmate hA hA' hR hR' hA't hjw hw0 hx in
/-- The flag at the centre, seen from the opposite side of a face of the fan, changes the edge
function by the factor of the face, whatever the fourth flag is. -/
theorem edgeCoordinate_fan_far (hls : L'.localSystem = L.localSystem) (s : ℕ) (Y : Flag K m)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = m) :
    edgeCoordinate ![sideTriple G (c s) 1, Y, sideTriple G (c s) 2, sideTriple G' (c s) 0] a =
      edgeCoordinate ![sideTriple G (c s) 1, Y, sideTriple G (c s) 2, sideTriple G (c s) 0] a *
        fanFactor (fanRatio (A : Matrix (Fin m) (Fin m) K) (fun s => R s) j t) j w s 0 a b := by
  obtain ⟨hvx, -⟩ := (hasInnerCoordinates_iff_edgeCoordinate hG).1 hx
  obtain ⟨Y₀, hY⟩ := QuotientGroup.mk_surjective (fanTransport T L c s • Y)
  have hT := fun i => congrFun (fanTriple_eq hG hmate hA hR s) i
  have hT' := congrFun (fanTriple_eq hG' hmate hA' hR' s) 0
  rw [fanTransport_congr hls] at hT'
  have hquad : ∀ (B : GL (Fin m) K) V, fanTransport T L c s • V = (B : Flag K m) →
      edgeCoordinate ![sideTriple G (c s) 1, Y, sideTriple G (c s) 2, V] a =
        frameEdgeFraction (R s : Matrix (Fin m) (Fin m) K) Y₀ (R (s + 1)) B a b := fun B V hV => by
    rw [← edgeCoordinate_smul (fanTransport T L c s)]
    refine Eq.trans ?_ (frameEdgeFraction_eq_edgeCoordinate ![R s, Y₀, R (s + 1), B] ha hb h).symm
    congr 1
    funext i
    fin_cases i
    exacts [hT 1, hY.symm, hT 2, hV]
  rw [hquad A' _ hT', hquad A _ (hT 0), hA't]
  exact frameEdgeFraction_fan_far (isGenericFrames_fan hG hmate hA hR fun f => (hvx f).1) hjw hw0
    s _ ha hb h

variable [CompactSpace M] {p : P} (hN : 0 < N) (hper : ∀ s, c (s + N) = c s)
  (hinj : Set.InjOn (fun s => (c s).1) (Set.Iio N))
  (hat : ∀ q, cornerPoint T q = p ↔ ∃ s < N, c s = q)
  (hls : L'.localSystem = L.localSystem)
  (hsame : ∀ f i, cornerPoint T (f, i) ≠ p → G' f i = G f i)
  {a : K} (ha : a ≠ 0)
  (hperiod : ∀ n, fanRatio (A : Matrix (Fin m) (Fin m) K) (fun s => R s) j t (n + N * w) =
    a * fanRatio (A : Matrix (Fin m) (Fin m) K) (fun s => R s) j t n)

include hN hper hat in
/-- The corners of the fan tend to its centre. -/
theorem cornerPoint_fan (s : ℕ) : cornerPoint T (c s) = p :=
  (hat _).2 ⟨s % N, Nat.mod_lt s hN, Function.Periodic.map_mod_nat (f := c) hper s⟩

include hG hG' hmate hA hA' hR hR' hA't hjw hw0 hx hr hN hper hinj hat ha hperiod in
/-- At a vertex on a side through the centre the reflected system has the value times the factors
of the two faces. -/
theorem eq_reflectedValue_of_side {x' : InnerVertex T.side m → K}
    (hx' : HasInnerCoordinates T L' x') {k k' : Fin 3} (hv : v.1 = Quot.mk _ (f, q))
    (hglue : VertexGlued T.side m (f, q) (g, q')) (hm : T.IsMate (f, k) (g, k'))
    (hk : faceWeight q (k + 2) = 0) (hk'0 : faceWeight q' k' = faceWeight q (k + 1))
    (hk'1 : faceWeight q' (k' + 1) = faceWeight q k) (hk'2 : faceWeight q' (k' + 2) = 0)
    (hkp : cornerPoint T (f, k) = p) :
    x' v = reflectedValue T c
      (fanRatio (A : Matrix (Fin m) (Fin m) K) (fun s => R s) j t) x N j w v := by
  obtain ⟨hvx, -⟩ := (hasInnerCoordinates_iff_edgeCoordinate hG).1 hx
  have hgen := isGenericFrames_fan hG hmate hA hR fun f => (hvx f).1
  set r := fanRatio (A : Matrix (Fin m) (Fin m) K) (fun s => R s) j t
  obtain ⟨s₀, -, e₀⟩ := (hat _).1 hkp
  set s := s₀ + (N - 1) with hs
  have ec : c (s + 1) = (f, k) := by rw [show s + 1 = s₀ + N by omega, hper, e₀]
  have em : ((c s).1, (c s).2 + 2) = (g, k') := by
    refine IdealTriangulation.IsMate.unique ?_ hm
    rw [← ec]
    exact (hmate s).symm
  obtain ⟨hf', hk'⟩ := Prod.mk.inj em
  have hsum := sum_faceWeight q k
  have h0 : faceWeight q k ≠ 0 := fun h => by simpa using eq_of_faceWeight_eq_zero h hk
  have h1 : faceWeight q (k + 1) ≠ 0 := fun h => by simpa using eq_of_faceWeight_eq_zero h hk
  have e₁ : faceFactor c r N j w f q =
      fanFactor r j w (s + 1) (faceWeight q k) (faceWeight q (k + 1)) 0 := by
    simpa [ec, hk] using faceFactor_eq (j := j) hN hper hinj ha hperiod (s + 1) q
  have e₂ : faceFactor c r N j w g q' =
      fanFactor r j w s (faceWeight q k) 0 (faceWeight q (k + 1)) := by
    rw [← hf', faceFactor_eq hN hper hinj ha hperiod s q', show (c s).2 + 2 = k' from hk', hk'0,
      show (c s).2 + 1 = k' + 2 by rw [← hk', add_assoc]; rfl, hk'2,
      show (c s).2 = k' + 1 by rw [← hk', add_assoc]; simp, hk'1]
  have hv₁ : v.1 = Quot.mk _ ((c (s + 1)).1, q) := by rw [ec]; exact hv
  have hk₁ : faceWeight q ((c (s + 1)).2 + 2) = 0 := by rw [ec]; exact hk
  rw [reflectedValue_eq_of_glued hv hglue, e₁, e₂,
    eq_frameEdgeFraction_fan hG' hmate hA' hR' hx' s hv₁ hk₁,
    eq_frameEdgeFraction_fan hG hmate hA hR hx s hv₁ hk₁, hA't, ec,
    frameEdgeFraction_fan_reflect hgen hr hjw hw0 s (Nat.pos_of_ne_zero h0)
      (Nat.pos_of_ne_zero h1) (by omega)]

include hG hG' hmate hA hA' hR hR' hA't hjw hw0 hx hr hN hper hinj hat hls hsame ha hperiod in
/-- **The system with the centre of the fan reflected has the values times the factors.** -/
theorem hasInnerCoordinates_reflectedValue :
    HasInnerCoordinates T L' (reflectedValue T c
      (fanRatio (A : Matrix (Fin m) (Fin m) K) (fun s => R s) j t) x N j w) := by
  obtain ⟨hvx, -⟩ := (hasInnerCoordinates_iff_edgeCoordinate hG).1 hx
  have hgen := isGenericFrames_fan hG hmate hA hR fun f => (hvx f).1
  set r := fanRatio (A : Matrix (Fin m) (Fin m) K) (fun s => R s) j t
  have hfan : ∀ f i, cornerPoint T (f, i) = p → ∃ s, c s = (f, i) := fun f i h => by
    obtain ⟨s, -, e⟩ := (hat _).1 h
    exact ⟨s, e⟩
  have hgen' : ∀ f, IsGenericTriple (G' f) := fun f => by
    by_cases hf : ∃ s, (c s).1 = f
    · obtain ⟨s, rfl⟩ := hf
      exact isGenericTriple_reflect hG hG' hmate hA hA' hR hR' hA't hjw hw0 hx hr s
    · have e : G' f = G f := funext fun i => hsame f i fun h => by
        obtain ⟨s, e⟩ := hfan f i h
        exact hf ⟨s, by rw [e]⟩
      exact e ▸ (hvx f).1
  obtain ⟨x', hx'⟩ := exists_hasInnerCoordinates_of_isGenericTriple hG' hgen'
  suffices h : x' = reflectedValue T c r x N j w from h ▸ hx'
  have hff := fun s (q : TriangleVertex m) => faceFactor_eq (j := j) hN hper hinj ha hperiod s q
  have hvf : ∀ {f}, (∀ i, cornerPoint T (f, i) ≠ p) →
      ∀ q : TriangleVertex m, faceFactor c r N j w f q = 1 := fun {f} h q =>
    faceFactor_eq_one fun s _ e => h (c s).2 (e ▸ cornerPoint_fan hN hper hat s)
  have hfar : ∀ f k, cornerPoint T (f, k) ≠ p → cornerPoint T (f, k + 1) ≠ p →
      ∀ (Y : Flag K m) (q : TriangleVertex m), faceWeight q (k + 2) = 0 →
        edgeCoordinate ![G f k, Y, G f (k + 1), G' f (k + 2)] (faceWeight q k) =
          edgeCoordinate ![G f k, Y, G f (k + 1), G f (k + 2)] (faceWeight q k) *
            faceFactor c r N j w f q := by
    intro f k hk0 hk1 Y q hk
    by_cases hk2 : cornerPoint T (f, k + 2) = p
    · obtain ⟨s, es⟩ := hfan _ _ hk2
      have h0 : faceWeight q k ≠ 0 := fun h => by simpa using eq_of_faceWeight_eq_zero h hk
      have h1 : faceWeight q (k + 1) ≠ 0 := fun h => by simpa using eq_of_faceWeight_eq_zero h hk
      have hsum := sum_faceWeight q k
      have e := edgeCoordinate_fan_far hG hG' hmate hA hA' hR hR' hA't hjw hw0 hx hls s Y
        (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero h1) (by omega)
      have ef := hff s q
      simp only [es, sideTriple, add_assoc] at e ef
      simp [hk] at e ef
      rw [e, ef]
    · rw [hsame f _ hk2, hvf (fun i => ?_) q, mul_one]
      obtain rfl | rfl | rfl : i = k ∨ i = k + 1 ∨ i = k + 2 := by
        fin_cases i <;> fin_cases k <;> decide
      exacts [hk0, hk1, hk2]
  funext v
  obtain ⟨⟨f, q⟩, hv⟩ := Quot.exists_rep v.1
  replace hv := hv.symm
  by_cases hq : ∀ i, faceWeight q i ≠ 0
  · rw [reflectedValue_eq_of_interior hv hq]
    by_cases hf : ∃ i, cornerPoint T (f, i) = p
    · obtain ⟨i, hi⟩ := hf
      obtain ⟨s, es⟩ := hfan _ _ hi
      obtain rfl : (c s).1 = f := by rw [es]
      rw [eq_frameVertexRatio_fan hG' hmate hA' hR' hx' s hv hq,
        eq_frameVertexRatio_fan hG hmate hA hR hx s hv hq, hA't, hff s q]
      exact frameVertexRatio_fan_reflect hgen hr hjw hw0 s (Nat.pos_of_ne_zero (hq _))
        (Nat.pos_of_ne_zero (hq _)) (Nat.pos_of_ne_zero (hq _)) (sum_faceWeight q _)
    · have hf' : ∀ i, cornerPoint T (f, i) ≠ p := fun i h => hf ⟨i, h⟩
      rw [hvf hf' q, mul_one, eq_vertexCoordinate hG' hx' hv hq, eq_vertexCoordinate hG hx hv hq,
        show G' f = G f from funext fun i => hsame f i (hf' i)]
  push Not at hq
  obtain ⟨i, hi⟩ := hq
  obtain ⟨k, rfl⟩ : ∃ k : Fin 3, k + 2 = i := ⟨i - 2, sub_add_cancel i 2⟩
  obtain ⟨⟨g, l⟩, hgl⟩ := exists_isMate_of_innerVertex hv hi
  obtain ⟨hend, hend'⟩ := cornerPoint_eq_of_isMate hgl
  have hsum := sum_faceWeight q k
  have h0 : faceWeight q k ≠ 0 := fun h => by simpa using eq_of_faceWeight_eq_zero h hi
  have h1 : faceWeight q (k + 1) ≠ 0 := fun h => by simpa using eq_of_faceWeight_eq_zero h hi
  obtain ⟨q', hw₀, hw₁, hw₂⟩ : ∃ q' : TriangleVertex m,
      faceWeight q' l = faceWeight q (k + 1) ∧ faceWeight q' (l + 1) = faceWeight q k ∧
        faceWeight q' (l + 2) = 0 :=
    ⟨_, faceWeight_sideVertex ⟨by omega, faceWeight_lt q _, faceWeight_lt q _⟩ l⟩
  have hglue : VertexGlued T.side m (f, q) (g, q') := ⟨k, l, hgl.1, hgl.2, hi, hw₂, hw₀, hw₁⟩
  have hv' : v.1 = Quot.mk _ (g, q') := hv.trans (Quot.sound hglue)
  by_cases hk0 : cornerPoint T (f, k) = p
  · exact eq_reflectedValue_of_side hG hG' hmate hA hA' hR hR' hA't hjw hw0 hx hr hN hper hinj
      hat ha hperiod hx' hv hglue hgl hi hw₀ hw₁ hw₂ hk0
  by_cases hk1 : cornerPoint T (f, k + 1) = p
  · exact eq_reflectedValue_of_side hG hG' hmate hA hA' hR hR' hA't hjw hw0 hx hr hN hper hinj
      hat ha hperiod hx' hv' ⟨l, k, hgl.symm.1, hgl.symm.2, hw₂, hi, hw₁.symm, hw₀.symm⟩
      hgl.symm hw₂ hw₁.symm hw₀.symm hi (hend'.symm.trans hk1)
  have hl1 : cornerPoint T (g, l + 1) ≠ p := fun h => hk0 (hend.trans h)
  have hl0 : cornerPoint T (g, l) ≠ p := fun h => hk1 (hend'.trans h)
  rw [reflectedValue_eq_of_glued hv hglue, eq_edgeCoordinate hG' hx' hv hi hgl,
    eq_edgeCoordinate hG hx hv hi hgl]
  set C := centreCrossing T L (f, k) (g, l) with hC
  obtain ⟨hC0, hC1⟩ := centreCrossing_smul_ends hG hgl
  rw [← hC] at hC0 hC1
  have hquad : ∀ (G₁ : F → Fin 3 → Flag K m) (L₁ : FramedLocalSystem K m P),
      L₁.localSystem = L.localSystem → G₁ f k = G f k → G₁ f (k + 1) = G f (k + 1) →
      sideQuad (T := T) L₁ G₁ (f, k) (g, l) =
        ![G f k, C⁻¹ • G₁ g (l + 2), G f (k + 1), G₁ f (k + 2)] := fun G₁ L₁ h e e' => by
    simp [sideQuad, sideTriple, centreCrossing_of_localSystem_eq h, e, e', hC]
  rw [hquad G' L' hls (hsame f k hk0) (hsame f _ hk1), hquad G L rfl rfl rfl,
    hfar f k hk0 hk1 _ q hi]
  have hback : ∀ Z : Flag K m,
      edgeCoordinate ![G f k, C⁻¹ • Z, G f (k + 1), G f (k + 2)] (faceWeight q k) =
        edgeCoordinate ![G g l, C • G f (k + 2), G g (l + 1), Z] (faceWeight q' l) := fun Z => by
    rw [← edgeCoordinate_exchange _ _ _ _ (Nat.pos_of_ne_zero h0) (faceWeight_lt q k),
      ← edgeCoordinate_smul C, hw₀, show m - faceWeight q k = faceWeight q (k + 1) by omega]
    congr 1
    funext i
    fin_cases i
    · simpa [sideTriple] using hC1
    · rfl
    · simpa [sideTriple] using hC0
    · simp
  rw [hback, hback, hfar g l hl0 hl1 _ q' hw₂]
  ring

end Fan

variable [CompactSpace M] [T2Space M] {L L' : FramedLocalSystem K m P} {p : P}

/-- A transformation triangular in a frame and in the reflected frame multiplies the multiples
along the fan it moves on by one number. -/
theorem exists_fanRatio_period {A A' μ : GL (Fin m) K} {R : ℕ → GL (Fin m) K} {t : K}
    (hjw : j + w + 1 = m) (hw0 : 0 < w)
    (hU : A⁻¹ * μ * A ∈ HigherTeichmuller.borelUpper m K)
    (hU' : A'⁻¹ * μ * A' ∈ HigherTeichmuller.borelUpper m K)
    (hA't : (A' : Matrix (Fin m) (Fin m) K) = reflectFrame (A : Matrix (Fin m) (Fin m) K) j t)
    (hR : ∀ s, R (s + N) = μ * R s) :
    ∃ a : K, a ≠ 0 ∧
      ∀ n, fanRatio (A : Matrix (Fin m) (Fin m) K) (fun s => R s) j t (n + N * w) =
        a * fanRatio (A : Matrix (Fin m) (Fin m) K) (fun s => R s) j t n := by
  have hdet : ∀ B : GL (Fin m) K, (B : Matrix (Fin m) (Fin m) K).det ≠ 0 := fun B =>
    ((Matrix.isUnit_iff_isUnit_det _).1 B.isUnit).ne_zero
  set U : GL (Fin m) K := A⁻¹ * μ * A with hUdef
  set U' : GL (Fin m) K := A'⁻¹ * μ * A' with hU'def
  have hdiag : ∀ i, (U : Matrix (Fin m) (Fin m) K) i i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.1 ((det_of_isUpperTriangular hU).symm.trans_ne (hdet U)) i
      (Finset.mem_univ i)
  refine ⟨(U : Matrix (Fin m) (Fin m) K) ⟨j, by omega⟩ ⟨j, by omega⟩ /
    (U : Matrix (Fin m) (Fin m) K) ⟨j + 1, by omega⟩ ⟨j + 1, by omega⟩,
    div_ne_zero (hdiag _) (hdiag _), fun n => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (hdiag _), mul_comm]
  refine fanRatio_period (M := (μ : Matrix (Fin m) (Fin m) K))
    (U' := (U' : Matrix (Fin m) (Fin m) K)) (hdet μ) hU ?_ (fun s => by rw [hR, Units.val_mul])
    (hdet A) hU' ?_ hjw hw0 n
  · rw [← Units.val_mul, ← Units.val_mul, hUdef]
    congr 1
    group
  · rw [← hA't, ← Units.val_mul, ← Units.val_mul, hU'def]
    congr 1
    group

/-- **A simple reflection at a puncture.** -/
theorem exists_reflection (hjw : j + w + 1 = m) (hw0 : 0 < w) (hN : 0 < N)
    (hper : ∀ s, c (s + N) = c s) (hmate : ∀ s, T.IsMate ((c s).1, (c s).2 + 2) (c (s + 1)))
    (hinj : Set.InjOn (fun s => (c s).1) (Set.Iio N))
    (hat : ∀ q, cornerPoint T q = p ↔ ∃ s < N, c s = q)
    (hp : (p : M) ∉ TopManifold.boundary 2 M) [DecidableEq P]
    (hW : IsWeylImage (Pi.mulSingle p (Equiv.swap (⟨j, by omega⟩ : Fin m) ⟨j + 1, by omega⟩)) L L')
    (hx : HasInnerCoordinates T L x) :
    ∃ (a : K) (r : ℕ → K), a ≠ 0 ∧ (∀ n, r n - r (n + 1) ≠ 0) ∧
      (∀ (s n : ℕ) (v : InnerVertex T.side m) (q : TriangleVertex m),
        v.1 = Quot.mk _ ((c s).1, q) → faceWeight q (c s).2 = j + 1 →
        faceWeight q ((c s).2 + 1) ≠ 0 → s * w + faceWeight q ((c s).2 + 2) = n + 1 →
          r n - r (n + 1) = x v * (r (n + 1) - r (n + 2))) ∧
      (∀ n, r (n + N * w) = a * r n) ∧
      ((∀ n, r n ≠ 0) → HasInnerCoordinates T L' (reflectedValue T c r x N j w)) := by
  classical
  have hpt := cornerPoint_fan hN hper hat
  have hnot : ∀ s, cornerPoint T ((c s).1, (c s).2 + 1) ≠ p := fun s h => by
    obtain ⟨t, ht, et⟩ := (hat _).1 h
    obtain ⟨u, hu, eu⟩ := (hat _).1 (hpt s)
    obtain rfl : t = u := hinj ht hu (by simp [et, eu])
    simpa using (Prod.mk.inj ((et.symm.trans eu).trans (Prod.mk.eta (p := c s)).symm)).2
  obtain ⟨G, hG⟩ := exists_centreFlags T L
  obtain ⟨G', hG'⟩ := exists_centreFlags T L'
  obtain ⟨hls, hflags⟩ := (isWeylImage_iff _ hG hG').1 hW
  have hsame : ∀ f i, cornerPoint T (f, i) ≠ p → G' f i = G f i := fun f i h => by
    by_cases hb : (cornerPoint T (f, i) : M) ∈ TopManifold.boundary 2 M
    · exact (hflags f i).1 hb
    · exact hasRelativePosition_one_iff.1 (by simpa [h] using (hflags f i).2 hb)
  obtain ⟨A, μ, R, hA, hμ, hshift, hR⟩ := exists_fanFrames (T := T) (L := L) hper hN G
  have hcorner : HasRelativePosition (A : Flag K m) (sideTriple G' (c 0) 0)
      (Equiv.swap (⟨j, by omega⟩ : Fin m) ⟨j + 1, by omega⟩) := by
    have h := (hflags (c 0).1 (c 0).2).2 (by rw [hpt]; exact hp)
    rw [hpt, Pi.mulSingle_eq_same] at h
    simpa [hA, sideTriple] using h
  obtain ⟨t, A', hA', hA't⟩ := exists_reflectFrame_of_hasRelativePosition A (by omega) hcorner
  have hR' : ∀ s, (R s : Flag K m) = fanTransport T L' c s • sideTriple G' (c s) 1 := fun s => by
    rw [fanTransport_congr hls, hR s]
    exact congrArg _ (hsame _ _ (hnot s)).symm
  have hμ' : ProjGenLinGroup.mk μ = fanTransport T L' c N := by rw [fanTransport_congr hls, hμ]
  obtain ⟨a, ha, hperiod⟩ := exists_fanRatio_period hjw hw0 (mul_centre_eq hG hmate hA hper hμ)
    (mul_centre_eq hG' hmate hA' hper hμ') hA't hshift
  obtain ⟨hvx, -⟩ := (hasInnerCoordinates_iff_edgeCoordinate hG).1 hx
  exact ⟨a, _, ha,
    fanRatio_gap_ne_zero (isGenericFrames_fan hG hmate hA hR fun f => (hvx f).1) hjw hw0,
    fun s n v q => fanRatio_recurrence hG hmate hA hR hjw hx s n, hperiod,
    fun hr => hasInnerCoordinates_reflectedValue hG hG' hmate hA hA' hR hR' hA't hjw hw0 hx hr hN
      hper hinj hat hls hsame ha hperiod⟩

end GarsideBaxter.DonaldsonThomas
