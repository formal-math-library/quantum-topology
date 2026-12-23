/-
The members of an unfolding as resolutions of its centre.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Clasper.SingularLink
import Canon.Lemmas.Clasper.TreeSurgery.CurveOps
import Canon.Lemmas.Links.Proofs.Clasper.ProperLink
import Canon.Lemmas.Links2.Proofs.Vassiliev.ResolutionUnique

/-!
# Unfoldings and resolutions

An unfolding of `Clasper.Link.vassilievFiltration.IsUnfolding` has a singular link in its centre,
and its members at the points with coordinates `±1` are links.  Along the segment from the centre to
such a point the double points are resolved, each to the side given by the sign of its coordinate.
So the links are the resolutions in the sense of `Canon.SingularProperLink.IsResolution`.

## Main results

* `Published.Links.Goussarov.doublePointEquiv`: the double points correspond to the coordinates.
* `Published.Links.Goussarov.isResolution_of_isUnfolding`: the members are resolutions.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Filter Function Module

namespace Published.Links.Goussarov

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive multiples of the first two vectors keep a frame positive. -/
theorem isPositiveFrame_smul {o : Orientation ℝ E (Fin (finrank ℝ E))} {h : finrank ℝ E = 3}
    {u v w : E} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Canon.IsPositiveFrame o (![r • u, s • v, w] ∘ Fin.cast h) ↔
      Canon.IsPositiveFrame o (![u, v, w] ∘ Fin.cast h) := by
  obtain ⟨g, -, hg⟩ := Canon.exists_frame_functional o h
  have e : ![r • u, s • v, w] = fun i => ![r, s, 1] i • ![u, v, w] i := by
    ext i
    fin_cases i <;> simp
  rw [hg, hg, e]
  have := g.map_smul_univ ![r, s, 1] ![u, v, w]
  rw [this]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_one, smul_eq_mul]
  exact mul_pos_iff_of_pos_left (mul_pos hr hs)

variable [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J 1 M]

/-- Positive frames of a tangent space are the same in both parts of the library. -/
theorem isPositiveFrame_iff {o : Manifold.Orientation J M} {x : M} {v : Fin 3 → E} :
    Clasper.IsPositiveFrame o x v ↔
      ∃ h : finrank ℝ E = 3, Canon.IsPositiveFrame (o.toOther.orient x) (v ∘ Fin.cast h) := by
  constructor
  · rintro ⟨h, b, hb, ho⟩
    refine ⟨h, ?_⟩
    rw [show v ∘ Fin.cast h = b from funext fun i => (hb i).symm]
    exact (Canon.isPositiveFrame_basis_iff (E := E) _ b).2 ho.symm
  · rintro ⟨h, hv⟩
    have hli : LinearIndependent ℝ (v ∘ Fin.cast h) := by
      obtain ⟨f, hf, -, hpos⟩ := hv
      by_contra hdep
      exact hpos.ne' (f.map_linearDependent _ hdep)
    let b : Basis (Fin (finrank ℝ E)) ℝ E :=
      basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp)
    have hb : (b : Fin (finrank ℝ E) → E) = v ∘ Fin.cast h := by simp [b]
    refine ⟨h, b, fun i => congrFun hb i, ?_⟩
    rw [← hb] at hv
    exact ((Canon.isPositiveFrame_basis_iff (E := E) _ b).1 hv).symm

end Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {a c k : ℕ} {F : (Fin k → ℝ) → Clasper.CurveParam a c → M}

variable (J) in
/-- The velocity with which a point of a family moves when the parameter of the family leaves zero
in the direction `v`. -/
def rate (F : (Fin k → ℝ) → Clasper.CurveParam a c → M) (v : Fin k → ℝ)
    (x : Clasper.CurveParam a c) : E :=
  Canon.curveVelocity J (fun s : ℝ => F (s • v) x) 0

/-- The velocity is the differential in the parameter, applied to the direction. -/
theorem rate_eq {x : Clasper.CurveParam a c}
    (hF : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) J (fun u => F u x) 0) (v : Fin k → ℝ) :
    rate J F v x = (mfderiv 𝓘(ℝ, Fin k → ℝ) J (fun u => F u x) 0 v : E) := by
  have h0 : (0 : ℝ) • v = 0 := zero_smul _ _
  generalize (0 : Fin k → ℝ) = y at h0 hF
  subst h0
  have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Fin k → ℝ) (fun s : ℝ => s • v) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const v).hasMFDerivAt
  have h2 := congrArg (fun A => A (1 : ℝ)) (hF.hasMFDerivAt.comp (0 : ℝ) h1).mfderiv
  exact h2.trans (congrArg (mfderiv 𝓘(ℝ, Fin k → ℝ) J (fun u => F u x) ((0 : ℝ) • v))
    (one_smul ℝ v))

/-- The velocity in the direction of a coordinate. -/
theorem rate_single (l : Fin k) (x : Clasper.CurveParam a c) :
    rate J F (Pi.single l 1) x = Clasper.drift J F 0 l x := by
  have h : (fun s : ℝ => F (s • Pi.single l 1) x) = fun s => F (update 0 l s) x := by
    ext s
    congr 1
    ext m
    by_cases hm : m = l
    · subst hm
      simp
    · simp [hm]
  rw [rate, h]
  rfl

/-- Two points of a family that coincide whenever one coordinate of the parameter vanishes separate
with a velocity proportional to that coordinate of the direction. -/
theorem rate_sub_rate {x y : Clasper.CurveParam a c}
    (hx : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) J (fun u => F u x) 0)
    (hy : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) J (fun u => F u y) 0) {l : Fin k}
    (h : ∀ u : Fin k → ℝ, u l = 0 → F u x = F u y) (v : Fin k → ℝ) :
    rate J F v x - rate J F v y = v l • (Clasper.drift J F 0 l x - Clasper.drift J F 0 l y) := by
  obtain ⟨A, hA⟩ : ∃ A : (Fin k → ℝ) →L[ℝ] E, ∀ v, rate J F v x = A v := ⟨_, rate_eq hx⟩
  obtain ⟨B, hB⟩ : ∃ B : (Fin k → ℝ) →L[ℝ] E, ∀ v, rate J F v y = B v := ⟨_, rate_eq hy⟩
  have hw : A (v - v l • Pi.single l 1) = B (v - v l • Pi.single l 1) := by
    rw [← hA, ← hB]
    have e : (fun s : ℝ => F (s • (v - v l • Pi.single l 1)) x) =
        fun s => F (s • (v - v l • Pi.single l 1)) y := funext fun s => h _ (by simp)
    rw [rate, e]
    rfl
  rw [map_sub, map_sub, map_smul, map_smul, ← hA, ← hA, ← hB, ← hB, rate_single, rate_single] at hw
  rw [smul_sub]
  exact sub_eq_sub_iff_sub_eq_sub.1 hw

section Unfolding

variable [IsManifold J 1 M] {o : Manifold.Orientation J M} {A B : Fin k → Clasper.CurveParam a c}
  {S : Canon.SingularProperLink J M c a}

/-- The parameters that meet in the centre of an unfolding are the marked ones. -/
theorem exists_sameParam (hF : Clasper.Link.vassilievFiltration.IsUnfolding o F A B)
    (h0 : F 0 = curvesOf S.circle S.arc) {p q : Canon.ComponentParam c a} (hp : p.IsValid)
    (hq : q.IsValid) (hpq : p.point S.circle S.arc = q.point S.circle S.arc)
    (hne : ¬p.IsSame q) :
    ∃ l, (Clasper.SameParam (ofComponent p) (A l) ∧ Clasper.SameParam (ofComponent q) (B l)) ∨
      (Clasper.SameParam (ofComponent p) (B l) ∧ Clasper.SameParam (ofComponent q) (A l)) := by
  rw [← curvesOf_ofComponent hp, ← curvesOf_ofComponent hq, ← h0] at hpq
  rcases ((hF.2.2 0).2.2.2.1 _ _).1 hpq with h | ⟨l, -, h⟩
  · exact absurd ((sameParam_ofComponent_iff hp hq).1 h) hne
  · exact ⟨l, h⟩

/-- The marked parameters give double points of the centre. -/
theorem apply_mem_doublePoints (hF : Clasper.Link.vassilievFiltration.IsUnfolding o F A B)
    (h0 : F 0 = curvesOf S.circle S.arc) (l : Fin k) : F 0 (A l) ∈ S.doublePoints := by
  have hAB := Clasper.not_sameParam_of_frame (fun u => (hF.2.2 u).2.2.2.1)
    (fun u l hl => (hF.2.2 u).2.2.2.2 l hl) l
  have he : F 0 (A l) = F 0 (B l) := ((hF.2.2 0).2.2.2.1 _ _).2
    (Or.inr ⟨l, rfl, Or.inl ⟨.refl _, .refl _⟩⟩)
  refine (Set.Finite.mem_toFinset _).2 ⟨toComponent (A l), toComponent (B l),
    isValid_toComponent _, isValid_toComponent _, fun h => hAB (isSame_toComponent_iff.1 h), ?_, ?_⟩
  · rw [h0]
    rfl
  · rw [he, h0]
    rfl

/-- The double points of the centre of an unfolding are numbered by the coordinates of the
parameter. -/
def doublePointEquiv (hF : Clasper.Link.vassilievFiltration.IsUnfolding o F A B)
    (h0 : F 0 = curvesOf S.circle S.arc) : Fin k ≃ S.doublePoints :=
  Equiv.ofBijective (fun l => ⟨F 0 (A l), apply_mem_doublePoints hF h0 l⟩) <| by
    have hinj := fun u => (hF.2.2 u).2.2.2.1
    refine ⟨fun l l' h => ?_, fun ⟨x, hx⟩ => ?_⟩
    · refine Clasper.SingularLink.marked_injective (S := F 0) (fun x y => ?_)
        (fun _ _ _ _ => Clasper.branchParam_injective hinj fun u l hl => (hF.2.2 u).2.2.2.2 l hl)
        (congrArg Subtype.val h)
      rw [Clasper.eq_iff_branchParam hinj 0 x y]
      simp only [Pi.zero_apply, true_and]
    · obtain ⟨p, q, hp, hq, hne, rfl, hqx⟩ := (Set.Finite.mem_toFinset _).1 hx
      obtain ⟨l, h⟩ := exists_sameParam hF h0 hp hq hqx.symm hne
      refine ⟨l, Subtype.ext ?_⟩
      rcases h with h | h
      · refine (((hinj 0 _ _).2 (Or.inl h.1)).symm.trans ?_)
        rw [h0, curvesOf_ofComponent hp]
      · refine (((hinj 0 _ _).2 (Or.inl h.2)).symm.trans ?_)
        rw [h0, curvesOf_ofComponent hq, hqx]

/-- The double point of a coordinate. -/
@[simp] theorem doublePointEquiv_apply (hF : Clasper.Link.vassilievFiltration.IsUnfolding o F A B)
    (h0 : F 0 = curvesOf S.circle S.arc) (l : Fin k) :
    (doublePointEquiv hF h0 l : M) = F 0 (A l) := rfl

variable [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] {P : Fin a × Bool → M}

/-- **The members of an unfolding are resolutions.**  The member at a point with coordinates `±1` is
the resolution of the centre with these signs. -/
theorem isResolution_of_isUnfolding (hF : Clasper.Link.vassilievFiltration.IsUnfolding o F A B)
    (h0 : F 0 = curvesOf S.circle S.arc) (ε : S.doublePoints → ℤˣ) {R : Clasper.Link J M P c}
    (hR : R.curves = F fun l => ((ε (doublePointEquiv hF h0 l) : ℤ) : ℝ)) :
    S.IsResolution o.toOther ε R.toProperLink.type := by
  set v : Fin k → ℝ := fun l => ((ε (doublePointEquiv hF h0 l) : ℤ) : ℝ) with hv
  have hv0 : ∀ l, v l ≠ 0 := fun l => by
    rcases Int.units_eq_one_or (ε (doublePointEquiv hF h0 l)) with h | h <;> simp [hv, h]
  set Φ : Fin c → ℝ × ℝ → M := fun j q => F (q.1 • v) (ofComponent (Sum.inl j, q.2))
  set Ψ : Fin a → ℝ × ℝ → M := fun i q => F (q.1 • v) (ofComponent (Sum.inr i, q.2))
  have hΦΨ : ∀ (p : Canon.ComponentParam c a) u, Sum.elim Φ Ψ p.1 (u, p.2) =
      F (u • v) (ofComponent p) := by
    rintro ⟨j | i, t⟩ u <;> rfl
  have hcentre : ∀ p : Canon.ComponentParam c a, p.IsValid → F ((0 : ℝ) • v) (ofComponent p) =
      p.point S.circle S.arc := fun p hp => by
    rw [zero_smul, h0, curvesOf_ofComponent hp]
  refine ⟨Φ, Ψ, ⟨fun j => ?_, fun i => ?_, fun j t => hcentre (Sum.inl j, t) trivial,
    fun i t ht => hcentre (Sum.inr i, t) ht, fun i u _ => ?_, fun u hu => ?_,
    fun x p q hp hq hpx hqx hne => ?_⟩, R.toProperLink, fun j t => ?_, fun i t ht => ?_, rfl⟩
  · exact (hF.2.1 j).comp (f := fun q : ℝ × ℝ => (q.1 • v, 2 * π * q.2))
      ((contDiff_fst.smul contDiff_const).contMDiff.prodMk
        (contDiff_const.mul contDiff_snd).contMDiff)
  · exact (hF.1 i).comp_contMDiffOn
      (f := fun q : ℝ × ℝ => (q.1 • v, projIcc (0 : ℝ) 1 zero_le_one q.2))
      ((contDiff_fst.smul contDiff_const).contMDiff.contMDiffOn.prodMk
        (contMDiffOn_projIcc.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2))
  · have h := (hF.2.2 (u • v)).2.2.1 i
    simp only [h0, curvesOf_inl] at h
    constructor
    · simpa [Ψ, ofComponent] using h.1
    · simpa [Ψ, ofComponent] using h.2
  · obtain ⟨γ, hγ⟩ := Clasper.TreeSurgery.exists_link_of_isUnfolding hF
      (hR ▸ Clasper.TreeSurgery.curveHomotopic_of_isUnfolding hF v) (u := u • v)
      fun l => mul_ne_zero hu.1.ne' (hv0 l)
    have h := γ.isProperLinkFamily
    simp only [← Clasper.Link.curves_inl γ (_, _), ← Clasper.Link.curves_inr γ (_, _), hγ] at h
    exact h
  · obtain ⟨l, hl⟩ := exists_sameParam hF h0 hp hq (hpx.trans hqx.symm) hne
    have hsame := fun u x y h => ((hF.2.2 u).2.2.2.1 x y).2 (Or.inl h)
    have hcoin : ∀ u : Fin k → ℝ, u l = 0 → F u (A l) = F u (B l) := fun u hu =>
      ((hF.2.2 u).2.2.2.1 _ _).2 (Or.inr ⟨l, hu, Or.inl ⟨.refl _, .refl _⟩⟩)
    obtain rfl : doublePointEquiv hF h0 l = x := Subtype.ext <| by
      rcases hl with hl | hl
      · rw [doublePointEquiv_apply, ← hpx, ← hsame 0 _ _ hl.1, h0, curvesOf_ofComponent hp]
      · rw [doublePointEquiv_apply, ← hqx, ← hsame 0 _ _ hl.2, h0, curvesOf_ofComponent hq]
    obtain ⟨hd, hf⟩ := isPositiveFrame_iff.1 ((hF.2.2 0).2.2.2.2 l rfl)
    refine ⟨hd, ?_⟩
    have hsm : ∀ y, MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) J (fun u => F u y) 0 := by
      rintro (⟨i, t⟩ | ⟨j, s⟩)
      · exact ((hF.1 i).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
      · exact ((hF.2.1 j).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have H : Canon.IsPositiveFrame (if ε (doublePointEquiv hF h0 l) = 1 then
          o.toOther.orient (doublePointEquiv hF h0 l : M) else
            -o.toOther.orient (doublePointEquiv hF h0 l : M))
        (![Clasper.velocity J (F 0) (A l), Clasper.velocity J (F 0) (B l),
          rate J F v (A l) - rate J F v (B l)] ∘ Fin.cast hd) := by
      rw [rate_sub_rate (hsm (A l)) (hsm (B l)) hcoin v]
      rcases Int.units_eq_one_or (ε (doublePointEquiv hF h0 l)) with h | h
      · rw [if_pos h, show v l = 1 by simp [hv, h], one_smul]
        exact hf
      · rw [if_neg (by rw [h]; decide), show v l = -1 by simp [hv, h], neg_one_smul]
        exact hf.neg_neg_third
    have hvel : ∀ r : Canon.ComponentParam c a, r.IsValid → ∀ y,
        Clasper.SameParam (ofComponent r) y → Clasper.velocity J (F 0) y =
          speed (ofComponent r) • r.velocity J S.circle S.arc := fun r hr y hy => by
      rw [← Clasper.velocity_eq_of_sameParam (hsame 0)
        (fun j => (hF.2.1 j).comp (contMDiff_const.prodMk contMDiff_id)) hy, h0,
        velocity_curvesOf S.isProperImmersionFamily.circle_smooth, toComponent_ofComponent hr]
    have hshift : ∀ r : Canon.ComponentParam c a, ∀ y, Clasper.SameParam (ofComponent r) y →
        r.shift J Φ Ψ = rate J F v y := fun r y hy => by
      have e : (fun u => Sum.elim Φ Ψ r.1 (u, r.2)) = fun u => F (u • v) y := funext fun u =>
        (hΦΨ r u).trans (hsame _ _ _ hy)
      rw [Canon.ComponentParam.shift, e]
      rfl
    rcases hl with hl | hl
    · rw [hvel p hp _ hl.1, hvel q hq _ hl.2, isPositiveFrame_smul (speed_pos _) (speed_pos _)] at H
      rwa [hshift p _ hl.1, hshift q _ hl.2]
    · have H' := H.swap_neg
      rw [hvel p hp _ hl.1, hvel q hq _ hl.2, isPositiveFrame_smul (speed_pos _) (speed_pos _),
        neg_sub] at H'
      rwa [hshift p _ hl.1, hshift q _ hl.2]
  · have h := congrFun hR (Sum.inr (j, 2 * π * t))
    simpa [Φ, ofComponent] using h
  · have h := congrFun hR (Sum.inl (i, projIcc 0 1 zero_le_one t))
    simpa [Ψ, ofComponent] using h

end Unfolding

end Published.Links.Goussarov
