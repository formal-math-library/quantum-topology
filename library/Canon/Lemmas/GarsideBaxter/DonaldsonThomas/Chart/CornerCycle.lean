/-
The cycles of corners round punctures and their monodromies.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Monodromy
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Spec
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.WeylImage
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.Corners
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Cycles of corners

Crossing the side after a corner and turning leads to the next corner at the same marked point.
Where this never stops the corners form a cycle, and the product of the crossings along it is a
monodromy round that point.  It is triangular at the flag of the corner, with a diagonal given by
the coordinates, whose entries differ outside the zeros of one polynomial.

## Main definitions and statements

* `GarsideBaxter.DonaldsonThomas.nextCorner`, `GarsideBaxter.DonaldsonThomas.IsClosedCorner`.
* `GarsideBaxter.DonaldsonThomas.cornerLoop`: the monodromy at a corner;
  `GarsideBaxter.DonaldsonThomas.isCornerMonodromy_cornerLoop`.
* `GarsideBaxter.DonaldsonThomas.cornerDiagonal`,
  `GarsideBaxter.DonaldsonThomas.isTriangularClass_cornerLoop`: its diagonal.
* `GarsideBaxter.DonaldsonThomas.isClosedCorner_of_notMem_boundary`: the corners at punctures.
* `GarsideBaxter.DonaldsonThomas.exists_polynomial_isRegularFamily`: generic regularity.
-/

open Surface FockGoncharov Function Matrix
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}
  {L : FramedLocalSystem K m P}

open Classical in
variable (T) in
/-- The side glued to a side, or the side itself. -/
def mateSide (q : F × Fin 3) : F × Fin 3 :=
  if h : ∃ q', T.IsMate q q' then h.choose else q

variable (T) in
/-- The next corner round the marked point, across the side after a corner. -/
def nextCorner (q : F × Fin 3) : F × Fin 3 :=
  open Classical in
  if ∃ q', T.IsMate q q' then ((mateSide T q).1, (mateSide T q).2 + 1) else q

/-- The chosen mate is the mate. -/
theorem mateSide_eq {q q' : F × Fin 3} (h : T.IsMate q q') : mateSide T q = q' := by
  have hex : ∃ q', T.IsMate q q' := ⟨q', h⟩
  rw [mateSide, dif_pos hex, h.unique hex.choose_spec]

/-- The next corner across a given mate. -/
theorem nextCorner_eq {q q' : F × Fin 3} (h : T.IsMate q q') :
    nextCorner T q = (q'.1, q'.2 + 1) := by
  rw [nextCorner, if_pos ⟨q', h⟩, mateSide_eq h]

/-- The chosen mate of a side with a mate is a mate. -/
theorem isMate_mateSide {q : F × Fin 3} (h : ∃ q', T.IsMate q q') : T.IsMate q (mateSide T q) := by
  obtain ⟨q', hq⟩ := h
  rwa [mateSide_eq hq]

/-- Corners on glued sides with the same next corner are equal. -/
theorem nextCorner_injOn : Set.InjOn (nextCorner T) {q | ∃ q', T.IsMate q q'} := by
  rintro q ⟨a, ha⟩ p ⟨b, hb⟩ h
  rw [nextCorner_eq ha, nextCorner_eq hb, Prod.mk.injEq, add_left_inj] at h
  exact ha.symm.unique (show T.IsMate a p from (Prod.ext h.1 h.2 : a = b) ▸ hb.symm)

variable (T) in
/-- The corners round the marked point of `q` are all followed by glued sides. -/
def IsClosedCorner (q : F × Fin 3) : Prop :=
  ∀ n, ∃ q', T.IsMate ((nextCorner T)^[n] q) q'

/-- The side at a closed corner has a mate. -/
theorem IsClosedCorner.mate {q : F × Fin 3} (h : IsClosedCorner T q) :
    T.IsMate q (mateSide T q) :=
  isMate_mateSide (h 0)

/-- The next corner of a closed corner is closed. -/
theorem IsClosedCorner.next {q : F × Fin 3} (h : IsClosedCorner T q) :
    IsClosedCorner T (nextCorner T q) := fun n => by
  rw [← iterate_succ_apply]
  exact h (n + 1)

/-- The corners after a closed corner are closed. -/
theorem IsClosedCorner.iterate {q : F × Fin 3} (h : IsClosedCorner T q) (n : ℕ) :
    IsClosedCorner T ((nextCorner T)^[n] q) := fun k => by
  rw [← iterate_add_apply]
  exact h (k + n)

/-- **Closed corners lie on cycles.** -/
theorem IsClosedCorner.mem_periodicPts {q : F × Fin 3} (h : IsClosedCorner T q) :
    q ∈ periodicPts (nextCorner T) := by
  have := T.finite_faces
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite fun n => (nextCorner T)^[n] q
  have key : ∀ i d, (nextCorner T)^[i + d] q = (nextCorner T)^[i] q →
      (nextCorner T)^[d] q = q := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro d e
      refine ih d (nextCorner_injOn (h _) (h _) ?_)
      rw [← iterate_succ_apply' (nextCorner T), ← iterate_succ_apply' (nextCorner T)]
      rwa [show (i + d).succ = i + 1 + d by omega]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact mk_mem_periodicPts (Nat.sub_pos_of_lt hlt)
      (key a (b - a) (by rw [Nat.add_sub_cancel' hlt.le]; exact hab.symm))
  · exact mk_mem_periodicPts (Nat.sub_pos_of_lt hlt)
      (key b (a - b) (by rw [Nat.add_sub_cancel' hlt.le]; exact hab))

/-- A corner before a closed one is closed. -/
theorem IsClosedCorner.of_isMate {q q' : F × Fin 3} (hq : T.IsMate q q')
    (h : IsClosedCorner T (q'.1, q'.2 + 1)) : IsClosedCorner T q := fun n => by
  cases n with
  | zero => exact ⟨q', hq⟩
  | succ n => rw [iterate_succ_apply, nextCorner_eq hq]; exact h n

open Classical in
variable (T L) in
/-- **The monodromy at a corner**: the crossings along its cycle; one where there is no cycle. -/
def cornerLoop (f : F) (i : Fin 3) : PGL(m, K) :=
  if IsClosedCorner T (f, i) then
    chainProduct (fun t => glueCrossing T L ((nextCorner T)^[t] (f, i)))
      (minimalPeriod (nextCorner T) (f, i))
  else 1

/-- A product along a chain split off at its first term. -/
theorem chainProduct_succ_shift (A : ℕ → PGL(m, K)) (n : ℕ) :
    chainProduct (fun t => A (t + 1)) n * A 0 = chainProduct A (n + 1) := by
  induction n with
  | zero => simp [chainProduct]
  | succ n ih => rw [chainProduct, chainProduct, mul_assoc, ih]

/-- A product along a chain depends on its terms below the length only. -/
theorem chainProduct_congr {A B : ℕ → PGL(m, K)} {n : ℕ} (h : ∀ t < n, A t = B t) :
    chainProduct A n = chainProduct B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chainProduct, chainProduct, h n (by omega), ih fun t ht => h t (by omega)]

/-- The next corner is glued to the corner. -/
theorem cornerGlued_nextCorner {q : F × Fin 3} (h : ∃ q', T.IsMate q q') :
    CornerGlued T.side q (nextCorner T q) := by
  obtain ⟨q', hq⟩ := h
  rw [nextCorner_eq hq, CornerGlued, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl, add_zero]
  exact hq

/-- Crossings along a chain carry glued flags along it. -/
theorem chainProduct_glueCrossing_smul {G : F → Fin 3 → Flag K m}
    (hG : IsGluedFlags T (glueCrossing T L) G) {q : F × Fin 3} (h : IsClosedCorner T q) (n : ℕ) :
    chainProduct (fun t => glueCrossing T L ((nextCorner T)^[t] q)) n • G q.1 q.2 =
      G ((nextCorner T)^[n] q).1 ((nextCorner T)^[n] q).2 := by
  induction n with
  | zero => simp [chainProduct]
  | succ n ih =>
    have hm := (h.iterate n).mate
    rw [chainProduct, mul_smul, ih, iterate_succ_apply', nextCorner_eq hm]
    exact (hG hm).1

/-- **The monodromies at the corners.** -/
theorem isCornerMonodromy_cornerLoop : IsCornerMonodromy T L (cornerLoop T L) where
  smul_eq G hG f i := by
    rw [cornerLoop]
    split_ifs with h
    · rw [chainProduct_glueCrossing_smul hG h]
      rw [iterate_minimalPeriod]
    · rw [one_smul]
  conj {f g k l} hq := by
    have e : nextCorner T (f, k) = (g, l + 1) := nextCorner_eq hq
    by_cases h : IsClosedCorner T (f, k)
    · have hs : IsClosedCorner T (g, l + 1) := e ▸ h.next
      have hp : minimalPeriod (nextCorner T) (g, l + 1) =
          minimalPeriod (nextCorner T) (f, k) := e ▸ minimalPeriod_apply h.mem_periodicPts
      rw [cornerLoop, if_pos hs, cornerLoop, if_pos h, hp, eq_mul_inv_iff_mul_eq]
      set X : ℕ → PGL(m, K) := fun t => glueCrossing T L ((nextCorner T)^[t] (f, k))
      have hshift : ∀ t, glueCrossing T L ((nextCorner T)^[t] (g, l + 1)) = X (t + 1) :=
        fun t => by rw [← e]; rfl
      rw [funext hshift, show glueCrossing T L (f, k) = X 0 from rfl, chainProduct_succ_shift,
        chainProduct]
      congr 1
      simp only [X, iterate_minimalPeriod, iterate_zero_apply]
    · have hs : ¬ IsClosedCorner T (g, l + 1) := fun hs => h (.of_isMate hq hs)
      rw [cornerLoop, if_neg hs, cornerLoop, if_neg h, mul_one, mul_inv_cancel]

variable (T) in
/-- **The diagonal of the monodromy at a corner**, from coordinates. -/
def cornerDiagonal {R : Type*} [CommMonoid R] (x : Cluster.InnerVertex T.side m → R)
    (q : F × Fin 3) (i : Fin m) : R :=
  ∏ t ∈ Finset.range (minimalPeriod (nextCorner T) q),
    stepDiagonal (faceValues T x (mateSide T ((nextCorner T)^[t] q)).1)
      (sideValues T x ((nextCorner T)^[t] q)) ((mateSide T ((nextCorner T)^[t] q)).2 + 1) i

/-- The diagonal commutes with homomorphisms. -/
theorem map_cornerDiagonal {R R' : Type*} [CommSemiring R] [CommSemiring R'] (φ : R →+* R')
    (x : Cluster.InnerVertex T.side m → R) (q : F × Fin 3) (i : Fin m) :
    φ (cornerDiagonal T x q i) = cornerDiagonal T (fun v => φ (x v)) q i := by
  simp only [cornerDiagonal, stepDiagonal, levelProduct, map_prod, map_mul]
  refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun n _ => congrArg₂ _ ?_ rfl
  simp only [sideValues, apply_dite φ, map_one]

variable [T2Space M]

/-- **The monodromy at a corner is triangular** at its flag, with this diagonal. -/
theorem isTriangularClass_cornerLoop (hm : 0 < m) {x : Cluster.InnerVertex T.side m → K}
    (hx : ∀ v, x v ≠ 0) (h : HasInnerCoordinates T L x) {G : F → Fin 3 → Flag K m}
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) {q : F × Fin 3}
    (hq : IsClosedCorner T q) :
    IsTriangularClass (projFrame (sideTriple G q) * cornerLoop T L q.1 q.2 *
      (projFrame (sideTriple G q))⁻¹) (cornerDiagonal T x q) := by
  obtain ⟨hv, hc⟩ := (hasInnerCoordinates_iff hm hx hG).1 h
  set c : ℕ → F × Fin 3 := fun t => (nextCorner T)^[t] q
  have hmate : ∀ t, T.IsMate (c t) (mateSide T (c t)) := fun t => (hq.iterate t).mate
  have hs := isTriangularClass_chainProduct (G := G) (fun f => (hv f).1) hm (q := c)
    (q' := fun t => mateSide T (c t))
    (fun t => (iterate_succ_apply' _ _ _).trans (nextCorner_eq (hmate t)))
    (fun t a _ _ => sideValues_ne_zero hx (c t) a) (minimalPeriod (nextCorner T) q)
  have hloop : cornerLoop T L q.1 q.2 = chainProduct (fun t =>
      crossingElement (sideTriple G (c t)) (sideTriple G (mateSide T (c t)))
        (sideValues T x (c t))) (minimalPeriod (nextCorner T) q) := by
    rw [cornerLoop, if_pos hq]
    exact chainProduct_congr fun t _ => by rw [glueCrossing_eq (hmate t), hc _ _ (hmate t)]
  rw [show c (minimalPeriod (nextCorner T) q) = q from iterate_minimalPeriod,
    show c 0 = q from rfl, ← hloop] at hs
  convert hs using 1
  funext i
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 1
  funext w
  exact (hv _).2 w

/-- **The monodromy at a corner is regular at its flag** where this diagonal is injective. -/
theorem isRegularAt_cornerLoop (hm : 0 < m) {x : Cluster.InnerVertex T.side m → K}
    (hx : ∀ v, x v ≠ 0) (h : HasInnerCoordinates T L x) {G : F → Fin 3 → Flag K m}
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) {q : F × Fin 3}
    (hq : IsClosedCorner T q) (hd : Injective (cornerDiagonal T x q)) :
    IsRegularAt (cornerLoop T L q.1 q.2) (G q.1 q.2) := by
  obtain ⟨B, hB, hBA, hBd⟩ := isTriangularClass_cornerLoop hm hx h hG hq
  set p := projFrame (sideTriple G q) with hp
  have hstd : IsRegularAt (ProjGenLinGroup.mk B) ((1 : GL (Fin m) K) : Flag K m) :=
    ⟨1, B, rfl, rfl, by simpa using hB, fun i j e => hd (by simpa [hBd] using e)⟩
  have e0 : p⁻¹ • ((1 : GL (Fin m) K) : Flag K m) = G q.1 q.2 := by
    rw [inv_smul_eq_iff]
    have := (projFrame_smul_first
      ((((hasInnerCoordinates_iff hm hx hG).1 h).1 q.1).1.rotate q.2) hm).1
    simp only [add_zero] at this
    rw [hp]
    exact this.symm
  have := hstd.smul p⁻¹
  rw [e0, hBA, inv_inv] at this
  convert this using 1
  group

omit [T2Space M] in
variable (T m) in
/-- **Generic regularity**: off the zeros of one polynomial the diagonals at all closed corners are
injective, over every field of characteristic zero. -/
theorem exists_polynomial_regular :
    ∃ q : MvPolynomial (Cluster.InnerVertex T.side m) ℚ, q ≠ 0 ∧
      ∀ (K : Type v) [Field K] [CharZero K] (x : Cluster.InnerVertex T.side m → K),
        MvPolynomial.aeval x q ≠ 0 →
          ∀ c, IsClosedCorner T c → Injective (cornerDiagonal T x c) := by
  classical
  have := T.finite_faces
  have : Fintype F := Fintype.ofFinite F
  let D := fun c => cornerDiagonal T (m := m)
    (fun v => (MvPolynomial.X v : MvPolynomial (Cluster.InnerVertex T.side m) ℚ)) c
  let q := ∏ p ∈ Finset.univ.filter (fun p : (F × Fin 3) × Fin m × Fin m =>
    IsClosedCorner T p.1 ∧ p.2.1 < p.2.2), (D p.1 p.2.2 - D p.1 p.2.1)
  have hD : ∀ (K : Type v) [Field K] [CharZero K] (x : Cluster.InnerVertex T.side m → K) c i,
      MvPolynomial.aeval x (D c i) = cornerDiagonal T x c i := fun K _ _ x c i => by
    refine (map_cornerDiagonal (MvPolynomial.aeval x).toRingHom _ c i).trans ?_
    congr 1
    funext v
    exact MvPolynomial.aeval_X x v
  refine ⟨q, fun h0 => ?_, fun K _ _ x hq c hc i j hij => ?_⟩
  · obtain ⟨⟨c, i, j⟩, hp, e⟩ := Finset.prod_eq_zero_iff.1 h0
    obtain ⟨hc, hij⟩ : IsClosedCorner T c ∧ i < j := by simpa using hp
    -- at the point with all coordinates `2` the diagonal increases
    have e2 := congrArg (MvPolynomial.aeval fun _ => (2 : ℚ)) e
    rw [map_sub, map_zero, sub_eq_zero] at e2
    have hval : ∀ i, MvPolynomial.aeval (fun _ => (2 : ℚ)) (D c i) =
        cornerDiagonal T (fun _ => (2 : ℚ)) c i := fun i => by
      refine (map_cornerDiagonal
        (MvPolynomial.aeval fun _ : Cluster.InnerVertex T.side m => (2 : ℚ)).toRingHom _ c
          i).trans ?_
      congr 1
      funext v
      exact MvPolynomial.aeval_X _ v
    rw [hval, hval] at e2
    have hpos : ∀ (d : F × Fin 3) (w : Fin 3) (n : ℕ),
        0 < sideValues T (m := m) (fun _ => (2 : ℚ)) d n ∧
          1 ≤ levelProduct (faceValues T (m := m) (fun _ => (2 : ℚ)) d.1) w n := fun d w n =>
      ⟨by rw [sideValues]; split_ifs <;> norm_num,
        Finset.one_le_prod fun _ _ => by norm_num [faceValues]⟩
    refine absurd e2 (ne_of_gt (Finset.prod_lt_prod_of_nonempty (fun t _ => ?_) (fun t _ => ?_) ?_))
    · exact Finset.prod_pos fun n _ => mul_pos (hpos _ 0 _).1
        (zero_lt_one.trans_le (hpos (mateSide T _) _ _).2)
    · set d := (nextCorner T)^[t] c
      set f : ℕ → ℚ := fun n => sideValues T (m := m) (fun _ => (2 : ℚ)) d (n + 1) *
        levelProduct (faceValues T (m := m) (fun _ => (2 : ℚ)) (mateSide T d).1)
          ((mateSide T d).2 + 1) (n + 1)
      show ∏ n ∈ Finset.range (i : ℕ), f n < ∏ n ∈ Finset.range (j : ℕ), f n
      have hf : ∀ n, n + 1 < m → 1 < f n := fun n hn => by
        refine lt_of_lt_of_le (show (1 : ℚ) < 2 by norm_num)
          (le_trans (le_of_eq ?_) (le_mul_of_one_le_right (hpos d 0 _).1.le
            (hpos (mateSide T d) _ _).2))
        rw [sideValues, dif_pos ⟨n.succ_pos, hn, hc t⟩]
      rw [← Finset.prod_range_mul_prod_Ico _ (Fin.le_def.1 hij.le)]
      refine lt_mul_of_one_lt_right (Finset.prod_pos fun n hn => zero_lt_one.trans (hf n ?_))
        (lt_of_eq_of_lt Finset.prod_const_one.symm (Finset.prod_lt_prod_of_nonempty
          (fun _ _ => zero_lt_one) (fun n hn => hf n ?_)
          (Finset.nonempty_Ico.2 (Fin.lt_def.1 hij))))
      · have := Finset.mem_range.1 hn; omega
      · have := Finset.mem_Ico.1 hn; omega
    · exact ⟨0, Finset.mem_range.2 (minimalPeriod_pos_of_mem_periodicPts hc.mem_periodicPts)⟩
  · by_contra hne
    have key : ∀ i j, i < j → cornerDiagonal T x c i ≠ cornerDiagonal T x c j := fun i j hlt e =>
      hq (by
        rw [map_prod]
        refine Finset.prod_eq_zero (i := (c, i, j)) (by simp [hc, hlt]) ?_
        rw [map_sub, hD, hD, e, sub_self])
    rcases lt_or_gt_of_ne hne with hlt | hlt
    exacts [key i j hlt hij, key j i hlt hij.symm]

/-- **The corners at punctures are closed.** -/
theorem isClosedCorner_of_notMem_boundary [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {q : F × Fin 3}
    (h : (cornerPoint T q : M) ∉ TopManifold.boundary 2 M) : IsClosedCorner T q := by
  have key : ∀ q : F × Fin 3, (cornerPoint T q : M) ∉ TopManifold.boundary 2 M →
      ∃ q', T.IsMate q q' := fun q hq => by
    by_contra hne
    refine hq (mem_boundary_of_cornerTendsto (tendsto_cornerPoint T q.1 q.2) fun g l hgl => ?_)
    by_contra e
    exact hne ⟨(g, l), fun h => e h.symm, hgl.symm⟩
  have hpt : ∀ n, cornerPoint T ((nextCorner T)^[n] q) = cornerPoint T q := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', ← ih]
      exact (cornerPoint_eq_of_cornerGlued (cornerGlued_nextCorner
        (key _ (by rw [ih]; exact h)))).symm
  exact fun n => key _ (by rw [hpt]; exact h)

variable (T m) in
/-- **Generic regularity at the punctures**: off the zeros of one polynomial the loops at the
corners are a regular family of monodromies, so that every Weyl image exists and is unique. -/
theorem exists_polynomial_isRegularFamily [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (hm : 0 < m) :
    ∃ q : MvPolynomial (Cluster.InnerVertex T.side m) ℚ, q ≠ 0 ∧
      ∀ (K : Type v) [Field K] [CharZero K] (x : Cluster.InnerVertex T.side m → K),
        (∀ i, x i ≠ 0) → MvPolynomial.aeval x q ≠ 0 →
          ∀ L : FramedLocalSystem K m P, HasInnerCoordinates T L x →
            ∀ G : F → Fin 3 → Flag K m,
              (∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) →
                IsRegularFamily T L (cornerLoop T L) G := by
  obtain ⟨q, hq0, hq⟩ := exists_polynomial_regular.{u, v} m T
  exact ⟨q, hq0, fun K _ _ x hx hxq L h G hG => ⟨isCornerMonodromy_cornerLoop, fun f i hb =>
    isRegularAt_cornerLoop hm hx h hG (isClosedCorner_of_notMem_boundary hb)
      (hq K x hxq (f, i) (isClosedCorner_of_notMem_boundary hb))⟩⟩

end GarsideBaxter.DonaldsonThomas
