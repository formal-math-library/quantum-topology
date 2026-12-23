/-
The two orientations of an operator on weighted spaces over the cylinder on the 3-sphere.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.InstantonFloer.SobolevSections.Comparison
import Canon.Lemmas.InstantonFloer.SobolevSections.Framings
import Canon.Lemmas.InstantonFloer.SobolevSections.Stabilise

/-!
# The two orientations of an operator

Framings of a linear operator fall into two classes, those of relative sign `1` to a given framing
and those of relative sign `-1`.

## Main results

* `SingularInstanton.SobolevData.exists_opposite`: a framing of the opposite orientation.
* `SingularInstanton.SobolevData.HasSigns`: the operators whose framings have relative signs.
* `SingularInstanton.SobolevData.HasSigns.ncard_orientations`: such an operator has exactly two
  orientations if it has a framing.
-/

open scoped Quaternion Topology
open Filter MeasureTheory

noncomputable section

namespace SingularInstanton

universe u v

namespace Border

variable {U : Type u} {T : Type v}

variable [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {b : Border U T}

/-- It has the relative sign `1` to the framing. -/
theorem relSign_stabilise (hD : IsLinearMap ℝ fun u : U0 => D u) (hQ : (fun _ => 0) ∈ Q0)
    (hb : b.IsFraming D U0 T0 Q0) : relSign D (U0 : Set U) T0 Q0 b.stabilise b = 1 := by
  have h := hb.isUniquelySolvable_pad 1 rfl rfl
  have e1 : b.stabilise.padψ (b.m + 1) = b.padψ (b.m + 1) := funext fun j => dif_pos j.2
  have e2 : b.stabilise.padQ (b.n + 1) = b.padQ (b.n + 1) :=
    funext fun u => funext fun i => dif_pos i.2
  have e3 : b.stabilise.padM (b.m + 1) (b.n + 1) = b.padM (b.m + 1) (b.n + 1) := by
    ext i j
    exact (dif_pos i.2).trans (dif_pos j.2)
  rw [relSign_eq hD (hb.stabilise hQ) hb (μ := b.m + 1) (ν := b.n + 1) (a := 0) (b := 1) rfl rfl rfl
    rfl, e1, e2, e3, h.det_compMatrix_self hD]
  simp

end Border

namespace SobolevData

variable {S : SobolevData} {D : PairPath → PairPath} {b b' b'' : Border PairPath PairPath}
  {s s' : ℤ}

/-- Passing to classes commutes with adding an unknown. -/
theorem classBorder_stabilise (b : Border PairPath PairPath) :
    classBorder b.stabilise = (classBorder b).stabilise := by
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun j => ?_) rfl))))
  show toClass (if h : (j : ℕ) < b.m then b.ψ ⟨j, h⟩ else 0) =
    if h : (j : ℕ) < b.m then toClass (b.ψ ⟨j, h⟩) else 0
  split
  exacts [rfl, toClass_zero]

/-- Adding an unknown with its equation keeps the vectors smooth with compact support. -/
theorem IsTestBorder.stabilise (hb : S.IsTestBorder b) : S.IsTestBorder b.stabilise := by
  refine ⟨fun j => ?_, fun k => ?_⟩
  · change (if h : (j : ℕ) < b.m then b.ψ ⟨j, h⟩ else 0) ∈ _
    split
    exacts [hb.1 _, zero_mem_testSections]
  · change (fun u => if h : (k : ℕ) < b.n then b.Q u ⟨k, h⟩ else 0) ∈ _
    split
    exacts [hb.2 _, zero_mem_testForms]

/-- For all small weights the closure of the operator `D` is a linear operator. -/
def IsLinear (S : SobolevData) (D : PairPath → PairPath) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsLinearOn (S.extend D ε) (S.domain D ε) (S.values ε)

/-- The closure of a closable operator is linear. -/
theorem IsClosable.isLinear (hN : S.IsQuadratic S.norm) (hV : S.IsQuadratic S.valueNorm)
    (hD : S.IsClosable D) : S.IsLinear D :=
  Eventually.of_forall fun ε => ⟨⟨domainSubmodule hN hV hD.toIsTestOperator ε, rfl,
    isLinearMap_extend hN hV hD.toIsTestOperator (hD.eq_zero_of_isImage ε)⟩,
      hV.squareSubmodule ε, rfl⟩

section Linear

variable (hD : S.IsLinear D)
include hD

/-- A framing has the relative sign `1` to itself. -/
theorem hasRelSign_self (hb : S.IsFraming D b) : S.HasRelSign D b b 1 := by
  filter_upwards [hb.2, hD] with ε h ⟨⟨E, hE, hl⟩, F, hF⟩
  rw [← hE, ← hF] at h ⊢
  exact relSign_self h E.zero_mem F.zero_mem hl.map_zero

/-- Relative signs multiply. -/
theorem HasRelSign.mul (hb : S.IsFraming D b) (hb' : S.IsFraming D b') (hb'' : S.IsFraming D b'')
    (h : S.HasRelSign D b b' s) (h' : S.HasRelSign D b' b'' s') :
    S.HasRelSign D b b'' (s * s') := by
  filter_upwards [hb.2, hb'.2, hb''.2, hD, h, h'] with ε h1 h2 h3 ⟨⟨E, hE, hl⟩, F, hF⟩ h4 h5
  rw [← hE, ← hF] at h1 h2 h3 h4 h5 ⊢
  rw [← h4, ← h5]
  exact (relSign_mul hl h1 h2 h3 (h1.index_eq hl h2) (h2.index_eq hl h3)).symm

/-- The relative sign is symmetric. -/
theorem HasRelSign.symm (h : S.HasRelSign D b b' s) : S.HasRelSign D b' b s := by
  filter_upwards [hD, h] with ε ⟨⟨E, hE, hl⟩, F, hF⟩ h1
  rw [← hE, ← hF] at h1 ⊢
  rw [← h1]
  exact relSign_comm hl

/-- The relative sign of two framings is `1` or `-1`. -/
theorem HasRelSign.isUnit (hb : S.IsFraming D b) (hb' : S.IsFraming D b')
    (h : S.HasRelSign D b b' s) : IsUnit s := by
  obtain ⟨ε, h1, h2, ⟨⟨E, hE, hl⟩, F, hF⟩, h3⟩ := (hb.2.and (hb'.2.and (hD.and h))).exists
  rw [← hE, ← hF] at h1 h2 h3
  exact h3 ▸ isUnit_relSign hl h1 h2

/-- Reversing one equation of a framing gives a framing of relative sign `-1`. -/
theorem hasRelSign_reverse (hb : S.IsFraming D b) (i : Fin b.n) :
    S.HasRelSign D (b.negRow i) b (-1) := by
  filter_upwards [hb.2, hD] with ε h ⟨⟨E, hE, hl⟩, F, hF⟩
  rw [← hE, ← hF] at h ⊢
  exact (relSign_negRow_left (f := classBorder b) (fun _ => neg_mem_forms) F.zero_mem
    (fun _ ha _ hb => F.sub_mem ha hb) i).trans
      (congrArg Neg.neg (relSign_self h E.zero_mem F.zero_mem hl.map_zero))

/-- Adding an unknown with its equation to a framing gives a framing of relative sign `1`. -/
theorem IsFraming.stabilise (hb : S.IsFraming D b) :
    S.IsFraming D b.stabilise ∧ S.HasRelSign D b.stabilise b 1 := by
  refine ⟨⟨hb.1.stabilise, ?_⟩, ?_⟩ <;>
    filter_upwards [hb.2, hD] with ε h ⟨⟨E, hE, hl⟩, F, hF⟩ <;> rw [← hE, ← hF] at h ⊢ <;>
    rw [classBorder_stabilise]
  exacts [h.stabilise zero_mem_forms, Border.relSign_stabilise hl zero_mem_forms h]

/-- **The opposite orientation.**  For each framing there is one of relative sign `-1`. -/
theorem exists_opposite (hb : S.IsFraming D b) :
    ∃ b', S.IsFraming D b' ∧ S.HasRelSign D b' b (-1) := by
  obtain ⟨h1, h2⟩ := hb.stabilise hD
  have h3 := h1.negRow (Fin.last b.n)
  exact ⟨_, h3, by simpa using (hasRelSign_reverse hD h1 (Fin.last b.n)).mul hD h3 h1 hb h2⟩

end Linear

/-- The operator `D` has signs: for all small weights its closure is linear and two framings have
one and the same relative sign. -/
structure HasSigns (S : SobolevData) (D : PairPath → PairPath) : Prop where
  isLinear : S.IsLinear D
  hasSteadySigns : S.HasSteadySigns D

namespace HasSigns

variable (h : S.HasSigns D) {o o' : Set (Border PairPath PairPath)}
include h

/-- An orientation consists of the framings of relative sign `1` to any one of its elements. -/
theorem mem_iff (ho : o ∈ S.orientations D) (hb : b ∈ o) :
    b' ∈ o ↔ S.IsFraming D b' ∧ S.HasRelSign D b b' 1 := by
  obtain ⟨b₀, h0, rfl⟩ := ho
  exact and_congr_right fun hb' =>
    ⟨fun h1 => by simpa using (hb.2.symm h.isLinear).mul h.isLinear hb.1 h0 hb' h1,
      fun h1 => by simpa using hb.2.mul h.isLinear h0 hb.1 hb' h1⟩

/-- Framings of two different orientations have the relative sign `-1`. -/
theorem hasRelSign_of_ne (ho : o ∈ S.orientations D) (ho' : o' ∈ S.orientations D) (hne : o ≠ o')
    (hb : b ∈ o) (hb' : b' ∈ o') : S.HasRelSign D b b' (-1) := by
  have h1 : S.IsFraming D b := ((h.mem_iff ho hb).1 hb).1
  have h2 : S.IsFraming D b' := ((h.mem_iff ho' hb').1 hb').1
  obtain ⟨s, hs⟩ := h.hasSteadySigns h1 h2
  rcases Int.isUnit_iff.1 (hs.isUnit h.isLinear h1 h2) with rfl | rfl
  · refine absurd (Set.ext fun c => ?_) hne
    rw [h.mem_iff ho ((h.mem_iff ho hb).2 ⟨h2, hs⟩), h.mem_iff ho' hb']
  · exact hs

/-- **The opposite orientation** is that of a framing with one equation reversed. -/
theorem exists_negRow_mem (ho : o ∈ S.orientations D) (ho' : o' ∈ S.orientations D) (hne : o ≠ o') :
    ∃ b ∈ o, ∃ i : Fin b.n, b.negRow i ∈ o' := by
  obtain ⟨b, hb, rfl⟩ := id ho
  obtain ⟨c, hc, rfl⟩ := id ho'
  have hbb : b ∈ {b' | S.IsFraming D b' ∧ S.HasRelSign D b b' 1} :=
    ⟨hb, hasRelSign_self h.isLinear hb⟩
  obtain ⟨h1, h2⟩ := hb.stabilise h.isLinear
  have h3 := h1.negRow (Fin.last b.n)
  have h4 := hasRelSign_reverse h.isLinear h1 (Fin.last b.n)
  refine ⟨b.stabilise, ⟨h1, h2.symm h.isLinear⟩, Fin.last b.n, h3, ?_⟩
  have h5 := h.hasRelSign_of_ne ho' ho hne.symm ⟨hc, hasRelSign_self h.isLinear hc⟩ hbb
  have h6 := h4.mul h.isLinear h3 h1 hb h2
  simpa using h5.mul h.isLinear hc hb h3 (h6.symm h.isLinear)

/-- **Two orientations.**  An operator with signs that has a framing has exactly two
orientations. -/
theorem ncard_orientations (hb : S.IsFraming D b) : (S.orientations D).ncard = 2 := by
  obtain ⟨b₁, hb₁, h₁⟩ := exists_opposite h.isLinear hb
  have key : ∀ {c}, S.IsFraming D c → c ∈ {b' | S.IsFraming D b' ∧ S.HasRelSign D c b' 1} :=
    fun hc => ⟨hc, hasRelSign_self h.isLinear hc⟩
  have hne : {b' | S.IsFraming D b' ∧ S.HasRelSign D b b' 1} ≠
      {b' | S.IsFraming D b' ∧ S.HasRelSign D b₁ b' 1} := fun e => by
    have e1 := key hb₁
    rw [← e] at e1
    exact absurd ((e1.2.symm h.isLinear).unique h₁) (by decide)
  refine Set.ncard_eq_two.2 ⟨_, _, hne, Set.Subset.antisymm (fun o ho => ?_) ?_⟩
  · by_contra hn
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
    obtain ⟨c, hc, rfl⟩ := id ho
    have e1 := h.hasRelSign_of_ne ho ⟨b, hb, rfl⟩ hn.1 (key hc) (key hb)
    have e2 := h.hasRelSign_of_ne ho ⟨b₁, hb₁, rfl⟩ hn.2 (key hc) (key hb₁)
    have e3 := e2.mul h.isLinear hc hb₁ hb h₁
    exact absurd (e1.unique e3) (by decide)
  · rintro _ (rfl | rfl)
    exacts [⟨b, hb, rfl⟩, ⟨b₁, hb₁, rfl⟩]

end HasSigns

/-- Reversing an equation at the end reverses the sign of the transport. -/
theorem IsTransportSign.negRow_right {D : ℝ → ℝ → PairPath → PairPath}
    {b b' : ℝ → Border PairPath PairPath} {s : ℤ} (h : S.IsTransportSign D b b' s)
    (i : ∀ T, Fin (b' T).n) :
    S.IsTransportSign D b (fun T => (b' T).negRow (i T)) (-s) :=
  h.mono fun ε ⟨T₀, hT⟩ => ⟨T₀, fun T h' => by
    have e := hT T h'
    obtain ⟨⟨E, hE, hD⟩, F, hF⟩ := e.1 1 ⟨zero_le_one, le_rfl⟩
    rw [← hE, ← hF] at e ⊢
    exact e.negRow_right hD (fun _ => neg_mem_forms) (i T)⟩

end SobolevData

end SingularInstanton
