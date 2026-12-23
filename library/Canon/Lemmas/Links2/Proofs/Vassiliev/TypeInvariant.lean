/-
Invariants of type `k` of links with arcs: the notion of the proofs and the official one.
-/
import Canon.Clasper.TypeInvariant
import Canon.Lemmas.Links2.Proofs.Clasper.ProperLinkType
import Canon.Lemmas.Links2.Proofs.Vassiliev.UnfoldingExists

/-!
# Invariants of type `k` of links with arcs

The proofs take all links with `c` circles and `a` arcs in an oriented manifold at once, and
generate the Vassiliev–Goussarov filtration by the alternating sums of resolutions of singular
links.  The official filtration is for one pattern of end points, and its generators are the
alternating sums over the corners of unfoldings.  The two filtrations are the same.  So an
invariant of type `k` of the proofs is an official invariant of type `k` for every pattern.

## Main results

* `Published2.Links.Vassiliev.vassilievFiltration_eq`: the filtrations.
* `Published2.Links.Vassiliev.isProperLinkTypeInvariant_iff`: the invariants of type `k`, in a
  manifold with smooth boundary.
* `Published2.Links.Vassiliev.isProperLinkTypeInvariant_iff_of_boundaryless`: the same in a manifold
  without boundary.
* `Published2.Links.Vassiliev.existsUnique_comp_classHom`: the invariants of the proofs are the
  families of official invariants, one for each pattern.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function Module Canon
open Clasper (CurveParam branchParam)
open Clasper.Link.vassilievFiltration (IsUnfolding)

namespace Published2.Links.Vassiliev

/-- A sign as a unit of the integers. -/
def signEquiv : Bool ≃ ℤˣ where
  toFun b := if b then 1 else -1
  invFun u := decide (u = 1)
  left_inv b := by cases b <;> decide
  right_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-- An alternating sum over numbered signs, as one over functions to the units. -/
theorem sum_signs {D X : Type*} [Fintype D] [DecidableEq D] {k : ℕ} (e : Fin k ≃ D)
    (f : (Fin k → Bool) → X) :
    ∑ ε : Fin k → Bool, (∏ l, if ε l then (1 : ℤ) else (-1)) • Finsupp.single (f ε) (1 : ℤ) =
      ∑ ε : D → ℤˣ, Finsupp.single (f ((e.arrowCongr signEquiv).symm ε))
        ((∏ y, ε y : ℤˣ) : ℤ) := by
  refine Fintype.sum_equiv (e.arrowCongr signEquiv) _ _ fun ε => ?_
  rw [Equiv.symm_apply_apply, Finsupp.smul_single, smul_eq_mul, mul_one, Units.coe_prod]
  congr 1
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [Equiv.arrowCongr_apply, comp_apply, Equiv.symm_apply_apply, signEquiv,
    Equiv.coe_fn_mk]
  split_ifs <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a k : ℕ}

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
/-- Singular links with the same points have the same double points. -/
theorem doublePoints_congr {S S' : SingularProperLink J M c a}
    (hc : ∀ j t, S'.circle j t = S.circle j t)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, S'.arc i t = S.arc i t) :
    S'.doublePoints = S.doublePoints := by
  have hpt : ∀ p : ComponentParam c a, p.IsValid →
      p.point S'.circle S'.arc = p.point S.circle S.arc := by
    rintro ⟨j | i, t⟩ hp
    exacts [hc j t, ha i t hp]
  ext x
  rw [SingularProperLink.doublePoints, SingularProperLink.doublePoints, Set.Finite.mem_toFinset,
    Set.Finite.mem_toFinset]
  exact exists_congr fun p => exists_congr fun q => and_congr_right fun hp =>
    and_congr_right fun hq => by rw [hpt p hp, hpt q hq]

/-- Singular links with the same points have the same resolutions. -/
theorem isResolution_congr {S S' : SingularProperLink J M c a} {o : ManifoldOrientation J M}
    (hc : ∀ j t, S'.circle j t = S.circle j t)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, S'.arc i t = S.arc i t)
    (hS : S'.doublePoints = S.doublePoints) {ε : S.doublePoints → ℤˣ} {K : ProperLinkType J M c a}
    (h : S'.IsResolution o (fun x => ε ⟨x, hS ▸ x.2⟩) K) : S.IsResolution o ε K := by
  have hpt : ∀ p : ComponentParam c a, p.IsValid →
      p.point S'.circle S'.arc = p.point S.circle S.arc := by
    rintro ⟨j | i, t⟩ hp
    exacts [hc j t, ha i t hp]
  have hv : ∀ p : ComponentParam c a, p.IsValid →
      p.velocity J S'.circle S'.arc = p.velocity J S.circle S.arc := fun p hp =>
    velocity_congr_of_eventuallyEq hp (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hpt (p.1, t) (ComponentParam.isValid_iff.2 ht))
  obtain ⟨Φ, Ψ, ⟨h1, h2, h3, h4, h5, h6, h7⟩, L, hL⟩ := h
  refine ⟨Φ, Ψ, ⟨h1, h2, fun j t => (h3 j t).trans (hc j t), fun i t ht => (h4 i t ht).trans
    (ha i t ht), fun i u hu => ⟨(h5 i u hu).1.trans (ha i 0 (by simp)),
      (h5 i u hu).2.trans (ha i 1 (by simp))⟩, h6, fun x p q hp hq hpx hqx hne => ?_⟩, L, hL⟩
  have := h7 ⟨x, hS.symm ▸ x.2⟩ p q hp hq ((hpt p hp).trans hpx) ((hpt q hq).trans hqx) hne
  rwa [hv p hp, hv q hq] at this

variable (J c) in
/-- A formal sum of official links of one pattern, as a formal sum of links of the proofs. -/
def classHom (P : Fin a × Bool → M) :
    FreeAbelianGroup (Quot (Clasper.Link.Equivalent (I := J) (M := M) (P := P) (c := c))) →+
      (ProperLinkType J M c a →₀ ℤ) :=
  FreeAbelianGroup.lift (Quot.lift (fun γ => Finsupp.single γ.toProperLink.type 1) fun _ _ h =>
    congrArg (fun K => Finsupp.single K 1) (Quot.sound h.isIsotopic_toProperLink))

/-- The image of the class of a link. -/
theorem classHom_of {P : Fin a × Bool → M} (γ : Clasper.Link J M P c) :
    classHom J c P (FreeAbelianGroup.of (Quot.mk _ γ)) = Finsupp.single γ.toProperLink.type 1 :=
  FreeAbelianGroup.lift_apply_of _ _

variable {o : Manifold.Orientation J M}

/-- The alternating sums over the corners of unfoldings are alternating sums of resolutions. -/
theorem map_vassilievFiltration_le {P : Fin a × Bool → M} (γ₀ : Clasper.Link J M P c) (k : ℕ) :
    (Clasper.Link.vassilievFiltration o γ₀ k).map (classHom J c P) ≤
      vassilievFiltration c a o.toOther k := by
  classical
  rw [AddSubgroup.map_le_iff_le_comap]
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨F, A, B, R, hF, -, hR, rfl⟩
  refine AddSubgroup.subset_closure ⟨singularLink hF, ?_,
    fun ε => (R (((doubleEquiv hF).arrowCongr signEquiv).symm ε)).toProperLink.type,
    fun ε => ?_, ?_⟩
  · have := Fintype.card_congr (doubleEquiv hF)
    rw [Fintype.card_fin, Fintype.card_coe] at this
    exact this.symm
  · have h := isResolution_singularLink hF (((doubleEquiv hF).arrowCongr signEquiv).symm ε)
      (hR _)
    convert h using 1
    exact ((Equiv.apply_symm_apply ((doubleEquiv hF).arrowCongr signEquiv) ε)).symm
  · rw [map_sum]
    simp only [map_zsmul, classHom_of]
    exact sum_signs (doubleEquiv hF) fun ε => (R ε).toProperLink.type

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The centre of an unfolding is homotopic to the links at its corners. -/
theorem curveHomotopic_of_isUnfolding {F : (Fin k → ℝ) → CurveParam a c → M}
    {A B : Fin k → CurveParam a c} (hF : IsUnfolding o F A B) (u : Fin k → ℝ) :
    Clasper.CurveHomotopic (F 0) (F u) := by
  refine ⟨fun s => F (s • u), ?_, by simp, by simp, fun s i => (hF.2.2 (s • u)).2.2.1 i,
    fun s x y h => ((hF.2.2 (s • u)).2.2.2.1 x y).2 (Or.inl h)⟩
  refine Clasper.continuous_prod_curveParam (f := fun p : ℝ × CurveParam a c => F (p.1 • u) p.2)
    (fun i => ?_) fun j => ?_
  · exact (hF.1 i).continuous.comp ((continuous_fst.smul continuous_const).prodMk continuous_snd)
  · exact (hF.2.1 j).continuous.comp ((continuous_fst.smul continuous_const).prodMk continuous_snd)

/-- The alternating sums of resolutions are alternating sums over the corners of unfoldings. -/
theorem vassilievFiltration_le
    (hJ : ∀ L : ProperLink J M c a, ∃ (P : Fin a × Bool → M) (γ : Clasper.Link J M P c),
      Links.ProperLink.IsSame γ L) (k : ℕ) :
    vassilievFiltration c a o.toOther k ≤ ⨆ (P : Fin a × Bool → M) (γ₀ : Clasper.Link J M P c),
      (Clasper.Link.vassilievFiltration o γ₀ k).map (classHom J c P) := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨S, rfl, K, hK, rfl⟩
  have hdim : S.doublePoints.Nonempty → finrank ℝ E = 3 := by
    rintro ⟨x, hx⟩
    obtain ⟨p, q, hp, hq, hne, hpx, hqx⟩ := S.exists_branches ⟨x, hx⟩
    obtain ⟨Φ, Ψ, h, -⟩ := hK 1
    exact (h.2.2.2.2.2.2 ⟨x, hx⟩ p q hp hq hpx hqx hne).1
  obtain ⟨F, A, B, hF, hc, ha⟩ := exists_isUnfolding S o hdim hJ
  set P : Fin a × Bool → M := fun e => F 0 (Sum.inl (e.1, if e.2 then 1 else 0))
  have hR : ∀ ε : Fin S.doublePoints.card → Bool, ∃ γ : Clasper.Link J M P c,
      γ.curves = F fun l => if ε l then 1 else -1 := fun ε => by
    refine Clasper.Link.exists_curves_eq
      (fun i => (hF.1 i).comp (contMDiff_const.prodMk contMDiff_id))
      (fun j => (hF.2.1 j).comp (contMDiff_const.prodMk contMDiff_id))
      (hF.2.2 _).1 (hF.2.2 _).2.1 (fun x y => ?_) fun i => by simpa [P] using (hF.2.2 _).2.2.1 i
    refine ((hF.2.2 _).2.2.2.1 x y).trans (or_iff_left ?_)
    rintro ⟨l, hl, -⟩
    split_ifs at hl <;> simp at hl
  choose R hR using hR
  refine AddSubgroup.mem_iSup_of_mem P (AddSubgroup.mem_iSup_of_mem (R fun _ => true)
    ⟨_, AddSubgroup.subset_closure ⟨F, A, B, R, hF, ?_, hR, rfl⟩, ?_⟩)
  · rw [hR]
    exact curveHomotopic_of_isUnfolding hF _
  have hdp : (singularLink hF).doublePoints = S.doublePoints := doublePoints_congr hc ha
  set e : Fin S.doublePoints.card ≃ S.doublePoints :=
    (doubleEquiv hF).trans (Equiv.subtypeEquivRight fun x => by rw [hdp])
  rw [map_sum]
  simp only [map_zsmul, classHom_of]
  refine (sum_signs e fun ε => (R ε).toProperLink.type).trans (Finset.sum_congr rfl fun ε _ => ?_)
  congr 1
  refine isResolution_unique (isResolution_congr hc ha hdp ?_) (hK ε)
  have h := isResolution_singularLink hF ((e.arrowCongr signEquiv).symm ε) (hR _)
  convert h using 1
  funext x
  have hxS : (x : M) ∈ S.doublePoints := (Finset.ext_iff.1 hdp x).1 x.2
  have hx : e ((doubleEquiv hF).symm x) = ⟨x, hxS⟩ := Subtype.ext (by simp [e])
  exact (signEquiv.apply_symm_apply (ε ⟨x, hxS⟩)).symm.trans (by rw [← hx]; rfl)

/-- **The two Vassiliev–Goussarov filtrations are the same**: the `k`-th step of the filtration of
the proofs is generated by the official ones at all links of all patterns.  The hypothesis says that
every link of the proofs is an official link, see `Links.ProperLink.exists_isSame`. -/
theorem vassilievFiltration_eq
    (hJ : ∀ L : ProperLink J M c a, ∃ (P : Fin a × Bool → M) (γ : Clasper.Link J M P c),
      Links.ProperLink.IsSame γ L) (k : ℕ) :
    vassilievFiltration c a o.toOther k = ⨆ (P : Fin a × Bool → M) (γ₀ : Clasper.Link J M P c),
      (Clasper.Link.vassilievFiltration o γ₀ k).map (classHom J c P) :=
  le_antisymm (vassilievFiltration_le hJ k)
    (iSup_le fun _ => iSup_le fun γ₀ => map_vassilievFiltration_le γ₀ k)

/-- An additive map on the formal sums of links of the proofs is an invariant of type `k` exactly
when its restrictions to the official links of the patterns are, if every link of the proofs is an
official link. -/
theorem isProperLinkTypeInvariant_iff_of_forall
    (hJ : ∀ L : ProperLink J M c a, ∃ (P : Fin a × Bool → M) (γ : Clasper.Link J M P c),
      Links.ProperLink.IsSame γ L) (k : ℕ) {W : Type*} [AddCommGroup W]
    (v : (ProperLinkType J M c a →₀ ℤ) →+ W) :
    IsProperLinkTypeInvariant o.toOther k v ↔ ∀ P : Fin a × Bool → M,
      Clasper.Link.IsTypeInvariant o k (v.comp (classHom J c P)) := by
  rw [IsProperLinkTypeInvariant, vassilievFiltration_eq hJ]
  simp only [iSup_le_iff, AddSubgroup.map_le_iff_le_comap]
  refine forall_congr' fun P => ?_
  have h : Clasper.Link.IsTypeInvariant o k (v.comp (classHom J c P)) ↔
      ⨆ γ₀ : Clasper.Link J M P c, Clasper.Link.vassilievFiltration o γ₀ (k + 1) ≤
        (v.comp (classHom J c P)).ker := Iff.rfl
  rw [h, iSup_le_iff]
  rfl

/-- **Invariants of type `k` agree.**  In an oriented manifold with smooth boundary an additive map
on the formal sums of links of the proofs is an invariant of type `k` exactly when for every pattern
of end points its restriction to the official links of this pattern is an official invariant of
type `k`.  This holds for every `k` and every abelian group of values. -/
theorem isProperLinkTypeInvariant_iff {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N] [T2Space N]
    (o : ManifoldOrientation (𝓡∂ n) N) (k : ℕ) {W : Type*} [AddCommGroup W]
    (v : (ProperLinkType (𝓡∂ n) N c a →₀ ℤ) →+ W) :
    IsProperLinkTypeInvariant o k v ↔ ∀ P : Fin a × Bool → N,
      Clasper.Link.IsTypeInvariant (Manifold.Orientation.ofOther o) k
        (v.comp (classHom (𝓡∂ n) c P)) :=
  isProperLinkTypeInvariant_iff_of_forall (o := Manifold.Orientation.ofOther o)
    Links.ProperLink.exists_isSame k v

/-- In a manifold without boundary every link of the proofs is an official link: it has no arcs. -/
theorem exists_isSame_of_boundaryless [BoundarylessManifold J M] (L : ProperLink J M c a) :
    ∃ (P : Fin a × Bool → M) (γ : Clasper.Link J M P c), Links.ProperLink.IsSame γ L :=
  (Links.ProperLink.exists_isSame_iff L).2 fun i _ => absurd
    ((L.isProperLinkFamily.arc_boundary i 0 (by simp)).2 (by simp))
    ((J.isInteriorPoint_iff_not_isBoundaryPoint _).1 BoundarylessManifold.isInteriorPoint)

/-- Invariants of type `k` agree in oriented manifolds without boundary. -/
theorem isProperLinkTypeInvariant_iff_of_boundaryless [BoundarylessManifold J M]
    (o : ManifoldOrientation J M) (k : ℕ) {W : Type*} [AddCommGroup W]
    (v : (ProperLinkType J M c a →₀ ℤ) →+ W) :
    IsProperLinkTypeInvariant o k v ↔ ∀ P : Fin a × Bool → M,
      Clasper.Link.IsTypeInvariant (Manifold.Orientation.ofOther o) k
        (v.comp (classHom J c P)) :=
  isProperLinkTypeInvariant_iff_of_forall (o := Manifold.Orientation.ofOther o)
    exists_isSame_of_boundaryless k v

/-- The additive maps on the formal sums of links of the proofs are the families of additive maps on
the formal sums of official links, one for each pattern. -/
theorem existsUnique_comp_classHom
    (hJ : ∀ L : ProperLink J M c a, ∃ (P : Fin a × Bool → M) (γ : Clasper.Link J M P c),
      Links.ProperLink.IsSame γ L) {W : Type*} [AddCommGroup W]
    (f : ∀ P : Fin a × Bool → M,
      FreeAbelianGroup (Quot (Clasper.Link.Equivalent (I := J) (P := P) (c := c))) →+ W) :
    ∃! v : (ProperLinkType J M c a →₀ ℤ) →+ W, ∀ P, v.comp (classHom J c P) = f P := by
  have hK : ∀ K : ProperLinkType J M c a, ∃ (P : Fin a × Bool → M) (γ : Clasper.Link J M P c),
      γ.toProperLink.type = K := by
    rintro ⟨L⟩
    obtain ⟨P, γ, h⟩ := hJ L
    exact ⟨P, γ, Links.ProperLink.type_eq_type_iff_isIsotopic.2
      (h.isIsotopic_toProperLink.symm _ _)⟩
  choose P γ hγ using hK
  refine ⟨Finsupp.liftAddHom fun K => zmultiplesHom W (f (P K) (.of (Quot.mk _ (γ K)))),
    fun Q => ?_, fun v hv => ?_⟩
  · ext ⟨δ⟩
    have h := Links.ProperLink.type_eq_type_iff_isIsotopic.1 (hγ δ.toProperLink.type)
    have hP := Links.ProperLink.pattern_eq_of_isIsotopic h
    have key : ∀ (P' : Fin a × Bool → M) (γ' : Clasper.Link J M P' c), P' = Q →
        γ'.toProperLink.IsIsotopic δ.toProperLink →
          f P' (.of (Quot.mk _ γ')) = f Q (.of (Quot.mk _ δ)) := by
      rintro P' γ' rfl h'
      exact congrArg (fun x => f P' (.of x)) (Quot.sound (Clasper.Link.Equivalent.of_isIsotopic h'))
    show Finsupp.liftAddHom _ (classHom J c Q (.of (Quot.mk _ δ))) = f Q (.of (Quot.mk _ δ))
    rw [classHom_of, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
    exact key _ _ hP h
  · ext K
    have h := DFunLike.congr_fun (hv (P K)) (.of (Quot.mk _ (γ K)))
    rw [AddMonoidHom.comp_apply, classHom_of, hγ] at h
    simpa using h

end Published2.Links.Vassiliev
