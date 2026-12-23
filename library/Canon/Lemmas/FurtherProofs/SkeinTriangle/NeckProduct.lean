/-
Products of the maps which count solutions outside a neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CutCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.EvenEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkedCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.PartNumbers
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NullHomotopic
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TwoNecks

/-!
# Products outside a neck

The slice `J` is the boundary of a region in the cylinder over a slice `N`, and its generators have
even degree.  Each generator of `J` gives a chain map of `N`, which counts the solutions outside the
region.  The products of these maps and the identity are combinations of them, up to homotopy and
sign.  The coefficients are numbers of solutions inside the region and inside a larger one.

## Main definition

* `FurtherProofs.SkeinTriangle.outsideMatrix b θ`: the map of the generator `θ`.

## Main results

* `FurtherProofs.SkeinTriangle.exists_sum_outsideMatrix`: the map of a four-orbifold which is cut
  along a neck.
* `FurtherProofs.SkeinTriangle.IsInnerNeck.exists_mul`: products.
* `FurtherProofs.SkeinTriangle.IsInnerNeck.exists_one`: the identity.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold OrbifoldSpace SliceType

variable {N J : FloerSlice} {R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
    (Sum.elim (fun _ : Unit => N) noSlice)} {r r'}
  {b b' : Entries (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
    (Sum.elim (fun _ : Unit => N) noSlice)}

/-- The matrix of the numbers of solutions outside a neck with the class `θ` on the neck. -/
def outsideMatrix (b : Entries (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
    (Sum.elim (fun _ : Unit => N) noSlice)) (θ : J.Generator) :
    Matrix N.Generator N.Generator ℤ :=
  .of fun x y => b (Sum.rec (fun _ => x) fun _ => θ) (Sum.rec (fun _ => y) isEmptyElim)

private theorem isEven_of_ne (hJ : J.IsEven) (j : Unit ⊕ Unit) (hj : j ≠ .inl ()) :
    (Sum.elim (fun _ : Unit => N) (fun _ : Unit => J) j).IsEven := by
  rcases j with j | j
  exacts [(hj rfl).elim, hJ]

private theorem update_inl (θ : J.Generator) (x s : N.Generator) :
    update (fun j => Sum.rec (fun _ => x) (fun _ => θ) j :
      ∀ j, (Sum.elim (fun _ : Unit => N) (fun _ : Unit => J) j).Generator) (.inl ()) s =
      fun j => Sum.rec (fun _ => s) (fun _ => θ) j :=
  funext (Sum.rec (fun _ => update_self _ _ _) fun _ => update_of_ne Sum.inr_ne_inl _ _)

private theorem update_noSlice (x s : N.Generator) :
    update (fun j => Sum.rec (fun _ => x) isEmptyElim j :
      ∀ j, (Sum.elim (fun _ : Unit => N) noSlice j).Generator) (.inl ()) s =
      fun j => Sum.rec (fun _ => s) isEmptyElim j :=
  funext (Sum.rec (fun _ => update_self _ _ _) fun k => k.elim)

/-- Homotopic numbers outside a neck have homotopic matrices. -/
theorem exists_outsideMatrix (hJ : J.IsEven) (h : Entries.IsHomotopic r r' b b') :
    ∃ e : ℤˣ, ∀ θ, outsideMatrix b' θ - e • outsideMatrix b θ ∈ nullHomotopic N.differential := by
  obtain ⟨e, he⟩ := h.exists_frozen (i := .inl ()) (k := .inl ()) (isEven_of_ne hJ)
    (Sum.rec (fun _ hj => (hj rfl).elim) fun k => k.elim)
  exact ⟨e, fun θ => (he _ _ (update_inl θ) update_noSlice).imp fun k hk => hk.symm⟩

/-- The matrices of the numbers outside a neck commute with the differential. -/
theorem differential_mul_outsideMatrix (hJ : J.IsEven) (hb : R.IsCount r r' b) (θ : J.Generator) :
    N.differential * outsideMatrix b θ = outsideMatrix b θ * N.differential := by
  have h1 := hb.differential_mul_frozen (i := .inl ()) (k := .inl ()) (isEven_of_ne hJ)
    (Sum.rec (fun _ hj => (hj rfl).elim) fun k => k.elim) (update_inl θ) update_noSlice
  exact h1

/-- **The numbers of a part which is cut along a neck** are combinations of those outside the neck,
up to homotopy and sign.  The coefficients are the numbers inside. -/
theorem exists_sum_outsideMatrix (hJ : J.IsEven) {M : Type} [TopologicalSpace M]
    [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
    {F : QuaternionBundle T} {U : Set M}
    {X : Bordism (Sum.elim noSlice fun _ : Unit => N) (Sum.elim noSlice fun _ : Unit => N)}
    {L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J)}
    {R' : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice)} {left right c c'}
    (hX : X.IsComposite L R' left right c c') {q q' u} (hu : L.IsCount q q' u) {i V}
    (hR : R.IsIsomorphism R' i V) (hb : R.IsCount r r' b) {e e' m m' a S}
    (hXp : X.IsPart F U e e' m m' a S) {Y : Bordism (fun _ : Unit => N) fun _ : Unit => N} {a' S'}
    (hY : Y.IsPart F U (fun _ => e (.inr ())) (fun _ => e' (.inr ())) (fun _ => m (.inr ()))
      (fun _ => m' (.inr ())) a' S') {v} (hv : Y.IsCount (fun _ => 0) (fun _ => 0) v) :
    ∃ (s : ℤˣ) (k : Matrix N.Generator N.Generator ℤ),
      v.matrix = s • ∑ η, u (Sum.rec isEmptyElim isEmptyElim) (Sum.rec isEmptyElim fun _ => η) •
        outsideMatrix b η + (N.differential * k + k * N.differential) := by
  obtain ⟨b₁, hb₁⟩ := R'.exists_isCount hb.1 hb.2.1
  obtain ⟨e₁, he₁⟩ := exists_outsideMatrix hJ (hR.isHomotopic hb hb₁)
  obtain ⟨v', d, hv', hd, hvd⟩ := hXp.exists_isCount hY (Equiv.emptySum _ _).symm
    (Equiv.emptySum _ _).symm (fun _ => rfl) (fun _ => rfl) (fun _ => .rfl) (fun _ => .rfl)
    (fun _ => .rfl) (fun _ => .rfl) hv
  have := (Equiv.emptySum Empty Unit).subsingleton
  obtain ⟨e₃, hC⟩ := hX.exists_isCount_of_isEven hd.1 hd.2.1 Subsingleton.pairwise
    Subsingleton.pairwise (.inl hJ) hu hb₁
  obtain ⟨e₄, k₁, hk₁⟩ := hv'.exists_matrix
  obtain ⟨e₅, he₅⟩ := (X.isIsomorphism_refl.isHomotopic hC hd).exists_frozen (i := .inr ())
    (k := .inr ()) (fun _ hj => (hj (Subsingleton.elim _ _)).elim)
    fun _ hk => (hk (Subsingleton.elim _ _)).elim
  obtain ⟨k₂, hk₂⟩ := he₅ (fun x => Sum.rec isEmptyElim fun _ => x)
    (fun y => Sum.rec isEmptyElim fun _ => y)
    (fun x s => funext (Sum.rec (fun k => k.elim) fun _ => update_self _ _ _))
    fun x s => funext (Sum.rec (fun k => k.elim) fun _ => update_self _ _ _)
  have h1 (x y : N.Generator) := (Matrix.sum_apply x y Finset.univ fun η : J.Generator =>
    u (Sum.rec isEmptyElim isEmptyElim) (Sum.rec isEmptyElim fun _ => η) • outsideMatrix b₁ η).symm
  obtain ⟨k, hk⟩ := sum_sub_mem_nullHomotopic (D := N.differential) (m' := outsideMatrix b₁)
    (y := v'.matrix) (z := e₃ • ∑ η, u (Sum.rec isEmptyElim isEmptyElim)
      (Sum.rec isEmptyElim fun _ => η) • outsideMatrix b₁ η) he₁
    (by rw [sub_self]; exact zero_mem _) ⟨k₂, hk₂.symm.trans (congrArg₂ (fun a b => a - e₅ • b)
      (Matrix.ext fun x y => (hvd _ _ _ _ (fun _ => .rfl) fun _ => .rfl).symm)
      (Matrix.ext fun x y => congrArg ((e₃ : ℤ) * ·) (h1 x y)))⟩
    ⟨k₁, eq_sub_of_add_eq' hk₁.symm⟩
  replace hk : N.differential * k + k * N.differential = _ - _ := hk
  refine ⟨e₁ * e₃ * e₅ * e₄, -((e₁ * e₃ * e₅ * e₄) • k), ?_⟩
  rw [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, ← neg_add, ← smul_add, hk, smul_sub,
    smul_smul, Int.units_mul_self, one_smul, neg_sub, add_sub_cancel]

namespace IsInnerNeck

variable {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space)}
  {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × N.Space → ℝ} {β δ : ℝ}

/-- **The product of the maps of two necks** is made inside a longer neck. -/
theorem exists_mul {g : ℝ ≃ₜ ℝ}
    {P : Bordism (Sum.elim (fun _ : Unit ⊕ Unit => J) noSlice) (Sum.elim noSlice fun _ : Unit => J)}
    (h : IsInnerNeck N J c n f β δ) (hJ : J.IsEven) (hg : IsLonger g β δ) (hR : R.IsOuter c n f β)
    (hb : R.IsCount r r' b) (hP : P.IsPants c n f β g) {q q' p} (hp : P.IsCount q q' p) :
    ∃ s : ℤˣ, ∀ θ θ', ∃ k, ∑ η, p (Sum.rec (Sum.rec (fun _ => θ) fun _ => θ') isEmptyElim)
      (Sum.rec isEmptyElim fun _ => η) • outsideMatrix b η - s • (outsideMatrix b θ *
        outsideMatrix b θ') = N.differential * k + k * N.differential := by
  obtain ⟨X, L, R', _, _, _, _, a, S, a₁, S₁, a₂, S₂, hX, hXp, hL, hR'⟩ :=
    h.exists_isComposite_between
  obtain ⟨X₁, P₁, R₁, _, _, _, _, a₃, S₃, hX₁, hX₁p, ⟨a₄, S₄, hP₁⟩, a₅, S₅, hR₁⟩ :=
    h.exists_isComposite_around hg
  obtain ⟨a₆, S₆, h1⟩ := h.isOutside_early hR
  obtain ⟨b₁, c₁, hb₁, hc₁, hbc₁⟩ := hL.exists_isCount h1 (Equiv.sumEmpty _ _).symm
    (Equiv.sumComm _ _) (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => rfl) fun k => k.elim)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun k => k.elim)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun k => k.elim) hb
  obtain ⟨a₇, S₇, h2⟩ := h.isOutside_late hR
  obtain ⟨b₂, c₂, hb₂, hc₂, hbc₂⟩ := hR'.exists_isCount h2 (Equiv.sumComm _ _)
    (.refl _) (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun k => k.elim)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun k => k.elim)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun k => k.elim) hb
  obtain ⟨a₈, S₈, h3⟩ := h.isOutside_around hg hR
  obtain ⟨b₃, hb₃⟩ := R₁.exists_isCount hb.1 hb.2.1
  obtain ⟨e₃, he₃⟩ :=
    exists_outsideMatrix hJ ((h3.isIsomorphism hR₁).choose_spec.isHomotopic hb hb₃)
  obtain ⟨a₉, S₉, hP⟩ := hP
  obtain ⟨p₁, hp₁⟩ := P₁.exists_isCount hp.1 hp.2.1
  obtain ⟨e₄, rfl⟩ := ((hP.isIsomorphism hP₁).choose_spec.isHomotopic hp hp₁).exists_eq_smul
    (Sum.rec (fun _ => hJ) fun k => k.elim) (Sum.rec (fun k => k.elim) fun _ => hJ)
  obtain ⟨s, hs⟩ := Countable.exists_injective_nat ((Unit ⊕ Unit) ⊕ Unit)
  obtain ⟨s', hs'⟩ := Countable.exists_injective_nat (Empty ⊕ Unit)
  have : Subsingleton (Empty ⊕ Unit) := (Equiv.emptySum Empty Unit).subsingleton
  obtain ⟨e₇, hC₁⟩ := hX₁.exists_isCount_of_isEven hs hs' (by
      rintro (i | i) (j | j) hij
      exacts [.inl hJ, .inl hJ, .inr hJ, (hij rfl).elim]) Subsingleton.pairwise (.inl hJ) hp₁ hb₃
  obtain ⟨d', d, hd', hd, hdd'⟩ := hXp.exists_isCount hX₁p
    ((Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _).symm) (.refl _)
    (Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun k => k.elim) fun _ => rfl)
    (Sum.rec (Sum.rec (fun _ => .rfl) fun _ => .rfl) fun _ => .rfl)
    (Sum.rec (fun k => k.elim) fun _ => .rfl)
    (Sum.rec (Sum.rec (fun _ => .rfl) fun _ => .rfl) fun _ => .rfl)
    (Sum.rec (fun k => k.elim) fun _ => .rfl) hC₁
  obtain ⟨e₈, hC⟩ := hX.exists_isCount_of_isEven hd.1 hd.2.1 (by
      rintro ((i | i) | i) ((j | j) | j) hij
      exacts [(hij rfl).elim, .inr hJ, .inr hJ, .inl hJ, .inl hJ, .inl hJ, .inl hJ, .inl hJ,
        .inl hJ]) Subsingleton.pairwise (.inr ⟨isEmptyElim, fun _ => hJ⟩) hc₁ hc₂
  have hN' (k : Empty ⊕ Unit) (hk : k ≠ .inr ()) :
      (Sum.elim noSlice (fun _ : Unit => N) k).IsEven := (hk (Subsingleton.elim _ _)).elim
  obtain ⟨e₅, he₅⟩ := hd'.exists_frozen (i := .inr ()) (k := .inr ())
    (Sum.rec (fun _ _ => hJ) fun _ hj => (hj rfl).elim) hN'
  obtain ⟨e₆, he₆⟩ := (X.isIsomorphism_refl.isHomotopic hd hC).exists_frozen (i := .inl (.inl ()))
    (k := .inr ()) (Sum.rec (Sum.rec (fun _ hj => (hj rfl).elim) fun _ _ => hJ) fun _ _ => hJ) hN'
  obtain ⟨e₁, he₁⟩ := exists_outsideMatrix hJ hb₁
  obtain ⟨e₂, he₂⟩ := exists_outsideMatrix hJ hb₂
  refine ⟨e₃ * (e₅ * (e₇ * e₄)) * e₆ * (e₈ * (e₁ * e₂)), fun θ θ' => ?_⟩
  obtain ⟨k₁, hk₁⟩ := he₅ (fun x => Sum.rec (Sum.rec (fun _ => θ) fun _ => θ') fun _ => x)
    (fun y => Sum.rec isEmptyElim fun _ => y)
    (fun x s => funext (Sum.rec (fun _ => update_of_ne Sum.inl_ne_inr _ _)
      fun _ => update_self _ _ _))
    fun x s => funext (Sum.rec (fun k => k.elim) fun _ => update_self _ _ _)
  obtain ⟨k₂, hk₂⟩ := he₆ (fun x => Sum.rec (Sum.rec (fun _ => x) fun _ => θ) fun _ => θ')
    (fun y => Sum.rec isEmptyElim fun _ => y)
    (fun x s => funext (Sum.rec (Sum.rec (fun _ => update_self _ _ _)
      fun _ => update_of_ne (by simp) _ _) fun _ => update_of_ne Sum.inr_ne_inl _ _))
    fun x s => funext (Sum.rec (fun k => k.elim) fun _ => update_self _ _ _)
  have hm := differential_mul_outsideMatrix hJ hb
  have h4 := mul_sub_mem_nullHomotopic (he₁ θ) (he₂ θ')
    (mul_eq_of_sub_mem_nullHomotopic N.differential_mul_self (he₁ θ) (hm θ)) (hm θ')
  refine (sum_sub_mem_nullHomotopic (D := N.differential) (m' := outsideMatrix b₃)
    (z := .of fun x y => d (Sum.rec (Sum.rec (fun _ => x) fun _ => θ) fun _ => θ')
      (Sum.rec isEmptyElim fun _ => y)) (y := e₈ • (outsideMatrix b₁ θ * outsideMatrix b₂ θ'))
    he₃ ⟨k₁, hk₁.symm.trans ?_⟩ ⟨k₂, hk₂.symm.trans ?_⟩ ?_).imp fun k hk => hk.symm
  · rw [mul_smul, mul_smul]
    refine congrArg₂ (fun a b => a - e₅ • b) (Matrix.ext fun x y => hdd' _ _ _ _
      (Sum.rec (Sum.rec (fun _ => .rfl) fun _ => .rfl) fun _ => .rfl)
      (Sum.rec (fun k => k.elim) fun _ => .rfl)) (Matrix.ext fun x y => ?_)
    refine congrArg ((e₇ : ℤ) * ·) (Eq.trans ?_ (congrArg ((e₄ : ℤ) * ·)
      (Matrix.sum_apply _ _ _ _).symm))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun η _ => mul_assoc _ _ _
  · exact congrArg₂ (fun a b => a - e₆ • b) (Matrix.ext fun x y => congrArg ((e₈ : ℤ) * ·)
      (Finset.sum_congr rfl fun s _ => congrArg₂ (· * ·)
        (hbc₁ _ _ _ _ (Sum.rec (fun _ => .rfl) fun _ => .rfl)
          (Sum.rec (fun _ => .rfl) fun k => k.elim)).symm
        (hbc₂ _ _ _ _ (Sum.rec (fun _ => .rfl) fun _ => .rfl)
          (Sum.rec (fun _ => .rfl) fun k => k.elim)).symm)) rfl
  · rw [mul_smul, ← smul_sub]
    exact zsmul_mem h4 _

/-- **The identity** is made inside a neck. -/
theorem exists_one {L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J)}
    (h : IsInnerNeck N J c n f β δ) (hJ : J.IsEven) (hR : R.IsOuter c n f β)
    (hb : R.IsCount r r' b) (hL : L.IsInside c n f) {q q' u} (hu : L.IsCount q q' u) :
    ∃ (s : ℤˣ) (k : _), ∑ η, u (Sum.rec isEmptyElim isEmptyElim) (Sum.rec isEmptyElim fun _ => η) •
      outsideMatrix b η - s • 1 = N.differential * k + k * N.differential := by
  obtain ⟨X, L', R', _, _, _, _, a, S, hX, hXp, ⟨a₁, S₁, hL'⟩, a₂, S₂, hR'⟩ := h.exists_isComposite
  obtain ⟨a₃, S₃, hR⟩ := hR
  obtain ⟨a₄, S₄, hL⟩ := hL
  obtain ⟨u', hu'⟩ := L'.exists_isCount hu.1 hu.2.1
  obtain ⟨e₁, rfl⟩ := ((hL.isIsomorphism hL').choose_spec.isHomotopic hu hu').exists_eq_smul
    (Sum.rec (fun k => k.elim) fun k => k.elim) (Sum.rec (fun k => k.elim) fun _ => hJ)
  obtain ⟨Y, hY⟩ := N.exists_isCylinder
  have hrefl := MetricBundle.AgreesAlong.refl N.bundle.cylinder.toMetricBundle
  obtain ⟨a₅, S₅, hYp⟩ := IsMark.exists_isPart (F := N.bundle.cylinder) (N := N) (c := .refl _)
    (m := fun _ => .refl ℝ ℍ[ℝ]) ⟨hrefl.isPositive, fun _ _ _ => rfl, hrefl.isCovered⟩ rfl
    h.pos_left.le hY
  obtain ⟨v, hv⟩ := Y.exists_isCount (r := fun _ => 0) (r' := fun _ => 0)
    (injective_of_subsingleton _) (injective_of_subsingleton _)
  obtain ⟨e₂, k₂, hk₂⟩ := (hY.isHomotopic hv).exists_matrix
  obtain ⟨s, k₁, hk₁⟩ := exists_sum_outsideMatrix hJ hX hu' (hR.isIsomorphism hR').choose_spec hb
    hXp hYp hv
  refine ⟨e₁ * s * e₂, (e₁ * s) • (k₂ - k₁), ?_⟩
  have h1 := sub_eq_sub_iff_add_eq_add.2 ((hk₁.symm.trans hk₂).trans (add_comm _ _))
  have h2 : ∑ η, (e₁ • u) (Sum.rec isEmptyElim isEmptyElim) (Sum.rec isEmptyElim fun _ => η) •
      outsideMatrix b η = e₁ • ∑ η, u (Sum.rec isEmptyElim isEmptyElim)
        (Sum.rec isEmptyElim fun _ => η) • outsideMatrix b η := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun η _ => mul_smul (e₁ : ℤ) _ _
  rw [h2] at h1
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, mul_sub, sub_mul, sub_add_sub_comm, ← h1, smul_sub,
    mul_smul (e₁ * s) e₂]
  refine congrArg₂ (· - ·) (Eq.symm ?_) rfl
  rw [smul_smul, smul_smul, mul_assoc e₁ s s, Int.units_mul_self, mul_one, Int.units_mul_self,
    one_smul]

end IsInnerNeck

end FurtherProofs.SkeinTriangle
