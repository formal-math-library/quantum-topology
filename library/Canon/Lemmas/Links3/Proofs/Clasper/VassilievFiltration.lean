import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.Knot.VassilievFiltration
import Canon.Lemmas.Links3.Proofs.Clasper.VassilievGenerators

/-!
# The Vassiliev filtration of closed links in a 3-manifold

The official Vassiliev filtration, `Knot.vassilievFiltration`, resolves a singular link at the
corners of an unfolding, with one parameter for each double point. The proofs use
`Canon.vassilievFiltration`, which resolves a singular link, possibly with arcs, along one path for
each choice of signs. For closed links in an oriented 3-manifold without boundary, and with integer
coefficients, the two filtrations are one.

## Main definitions and results

* `Published3.Links.closedLinkClass`: the bijection between the isotopy classes of links.
* `Published3.Links.map_vassilievFiltration`: it carries one filtration to the other.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links

open Canon (ComponentParam SingularProperLink ProperLinkType ManifoldOrientation IsPositiveFrame)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]

omit [T2Space M] in
/-- Positive frames of the official orientation are those of the proofs. -/
theorem isPositiveFrame_ofOther {o : ManifoldOrientation J M} {p : M} {v : Fin 3 → E} :
    Clasper.IsPositiveFrame (Manifold.Orientation.ofOther o) p v ↔
      ∃ h : finrank ℝ E = 3, IsPositiveFrame (o.orient p) (v ∘ Fin.cast h) := by
  refine exists_congr fun h => ⟨fun ⟨b, hb, ho⟩ => ?_, fun hv => ?_⟩
  · have e : v ∘ Fin.cast h = b := funext fun i => (hb i).symm
    exact e ▸ (Canon.isPositiveFrame_basis_iff (E := E) _ b).2 ho.symm
  · obtain ⟨b, hb, ho⟩ := Manifold.exists_basis_of_isPositiveFrame hv
    exact ⟨b, fun i => congrFun hb i, ho⟩

omit [FiniteDimensional ℝ E] in
/-- Independent vectors of a three-dimensional space form a positive frame up to a sign. -/
theorem exists_sign_isPositiveFrame (o : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (h : finrank ℝ E = 3) {v : Fin 3 → E} (hv : LinearIndependent ℝ v) :
    ∃ σ : ℤˣ, IsPositiveFrame (if σ = 1 then o else -o) (v ∘ Fin.cast h) := by
  have : Nonempty (Fin (finrank ℝ E)) := ⟨Fin.cast h.symm 0⟩
  set b := basisOfLinearIndependentOfCardEqFinrank (hv.comp _ (Fin.cast_injective h)) (by simp)
  have hb : v ∘ Fin.cast h = b := by simp [b]
  rcases b.orientation_eq_or_eq_neg o with ho | ho
  · exact ⟨1, by simpa [hb] using (Canon.isPositiveFrame_basis_iff o b).2 ho⟩
  · refine ⟨-1, ?_⟩
    rw [if_neg (by decide), hb]
    exact (Canon.isPositiveFrame_basis_iff _ b).2 (by rw [ho]; exact neg_neg b.orientation)

variable {c k : ℕ} [BoundarylessManifold J M]

/-- The link of the proofs with the curves of an official closed link. -/
def closedLink (L : Knot.Link J M c) : Canon.ProperLink J M c 0 :=
  (Clasper.Link.ofLink (P := fun e => e.1.elim0) L).toProperLink

/-- Official closed links are isotopic exactly when the links of the proofs are. -/
theorem isIsotopic_closedLink {L L' : Knot.Link J M c} :
    (closedLink L).IsIsotopic (closedLink L') ↔ L.IsotopicB L' := by
  refine ⟨fun h => (Clasper.Link.Equivalent.of_isIsotopic h).isotopic_toLink, fun h => ?_⟩
  obtain ⟨F, hF, rfl, rfl⟩ := h
  refine .rel _ _ ⟨fun i q => F q.1 i (2 * Real.pi * q.2),
    fun i q => (closedLink (F q.1)).arc i q.2, fun i => ?_, fun i => i.elim0,
    fun u => (closedLink (F u)).isProperLinkFamily,
    fun i => i.elim0, fun i t => ⟨rfl, rfl⟩, fun i => i.elim0⟩
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun q : ℝ × ℝ => F q.1 i q.2 := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hF i
  exact h1.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff

/-- An official link without arcs has the curves of its closed link. -/
theorem type_closedLink {P : Fin 0 × Bool → M} {γ : Clasper.Link J M P c}
    {L : Canon.ProperLink J M c 0} (h : SameCurves γ.curves L.circle L.arc) :
    (closedLink γ.toLink).type = L.type :=
  Canon.ProperLink.type_congr (fun j t => (h.1 j t).symm) fun i => i.elim0

/-- The isotopy classes of official closed links are those of the proofs. -/
def closedLinkClass : Quot (Knot.Link.IsotopicB (I := J) (M := M) (n := c)) ≃
    ProperLinkType J M c 0 :=
  Equiv.ofBijective (Quot.map closedLink fun _ _ h => isIsotopic_closedLink.2 h) <| by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · induction x using Quot.ind with | mk L => ?_
      induction y using Quot.ind with | mk L' => ?_
      exact Quot.sound (isIsotopic_closedLink.1 ((Relation.EqvGen.is_equivalence _).eqvGen_iff.1
        (Quot.eqvGen_exact h)))
    · induction y using Quot.ind with | mk L => ?_
      obtain ⟨γ, h⟩ := exists_link_sameCurves (P := fun e => e.1.elim0)
        (hasBoundaryFunctions_boundaryless J M) L fun i => i.elim0
      exact ⟨Quot.mk _ γ.toLink, type_closedLink h⟩

/-- The alternating sum of an official complete resolution in the terms of the proofs. -/
theorem domCongr_sum (T : (Fin k → Bool) → Knot.Link J M c) :
    Finsupp.domCongr closedLinkClass (∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        Finsupp.single (Quot.mk _ (T ε)) (1 : ℤ)) =
      ∑ δ : Fin k → Bool, Finsupp.single (closedLink (T δ)).type
        (∏ l, if δ l then (1 : ℤ) else -1) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Clasper.prod_sign_eq_neg_one_pow, map_zsmul, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl

/-- The official generators of the Vassiliev filtration are in the filtration of the proofs. -/
theorem domCongr_sum_mem (hdim : finrank ℝ E = 3) (o : ManifoldOrientation J M)
    {K : Knot.MarkedSingularLink J M c k} {T : (Fin k → Bool) → Knot.Link J M c}
    (h : K.IsUnsignedResolution T) :
    Finsupp.domCongr closedLinkClass (∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        Finsupp.single (Quot.mk _ (T ε)) (1 : ℤ)) ∈ Canon.vassilievFiltration c 0 o k := by
  obtain ⟨F, hF, hT⟩ := h
  have hJ := hasBoundaryFunctions_boundaryless J M
  set γ := Clasper.SingularLink.ofKnot (P₀ := fun e => e.1.elim0) K
  obtain ⟨S, hc, -, hD⟩ := (exists_singularLink_iff hJ (C := γ.curves)
    (circle := fun j t => K j (2 * Real.pi * t)) (arc := fun i => i.elim0)
    ⟨fun j t => rfl, fun i => i.elim0⟩ (fun i => i.elim0) γ.doublePoints).1 ⟨γ, rfl, rfl⟩
  have hU : IsUnfolded S (Clasper.closedFamily F) (fun l => Sum.inr (K.branch l true))
      fun l => Sum.inr (K.branch l false) :=
    ⟨fun i => i.elim0, hF.1, ⟨fun j t => by rw [hc]; exact (hF.2.1 j _).symm, fun i => i.elim0⟩,
      Clasper.velocity_closedFamily_ne_zero hF, fun u => Clasper.isProper_of_boundaryless _,
      fun u i => i.elim0, Clasper.closedFamily_eq_iff hF⟩
  set f : Fin k → S.doublePoints := fun l => ⟨K (K.branch l true).1 (K.branch l true).2,
    hD ▸ (Clasper.SingularLink.mem_doublePoints_ofKnot K _).2 ⟨l, rfl⟩⟩ with hf
  have hbij : Bijective f := by
    refine (Fintype.bijective_iff_surjective_and_card f).2 ⟨fun x => ?_, ?_⟩
    · have hx : (x : M) ∈ γ.doublePoints := hD.subset x.2
      obtain ⟨l, hl⟩ := (Clasper.SingularLink.mem_doublePoints_ofKnot K _).1 hx
      exact ⟨l, Subtype.ext hl⟩
    · rw [Fintype.card_fin, Fintype.card_coe, hD, Clasper.SingularLink.card_doublePoints_ofKnot]
  have hσ := fun l => exists_sign_isPositiveFrame
    (o.orient (Clasper.closedFamily F 0 (Sum.inr (K.branch l true)))) hdim (hF.2.2.2.2 0 l rfl)
  choose σ hσ using hσ
  rw [domCongr_sum]
  exact hU.sum_mem hJ (Equiv.ofBijective f hbij).symm (fun x => (hF.2.1 _ _).trans
    (congrArg Subtype.val ((Equiv.ofBijective f hbij).apply_symm_apply x)))
    (fun l => ⟨hdim, hσ l⟩) fun δ => ⟨fun j t => hT δ j _, fun i => i.elim0⟩

/-- **The Vassiliev filtration.** In an oriented 3-manifold without boundary the bijection between
the isotopy classes of closed links carries the official Vassiliev filtration over the integers to
that of the proofs. -/
theorem map_vassilievFiltration (hdim : finrank ℝ E = 3) (o : ManifoldOrientation J M) (k : ℕ) :
    (Knot.vassilievFiltration ℤ J M c k).toAddSubgroup.map
        (Finsupp.domCongr closedLinkClass : _ ≃+ (ProperLinkType J M c 0 →₀ ℤ)).toAddMonoidHom =
      Canon.vassilievFiltration c 0 o k := by
  have hJ := hasBoundaryFunctions_boundaryless J M
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨K, T, h, rfl⟩
      exact domCongr_sum_mem hdim o h
    · rw [map_zero]
      exact AddSubgroup.zero_mem _
    · intro x y _ _ h h'
      rw [map_add]
      exact AddSubgroup.add_mem _ h h'
    · intro n x _ h
      rw [map_zsmul]
      exact AddSubgroup.zsmul_mem _ h n
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨S, hS, K, hK, rfl⟩
    obtain ⟨F, A, B, T, hF, hpos, hT, hsum⟩ := exists_sum_corners_eq hJ hdim hS hK
    choose R hR using fun δ => exists_link_sameCurves (P := fun e => e.1.elim0) hJ (T δ)
      fun i => i.elim0
    have hRF : ∀ δ, (R δ).curves = F fun l => if δ l then 1 else -1 := fun δ => funext fun x =>
      ((hR δ).point_eq x).symm.trans ((hT δ).point_eq x)
    refine ⟨_, Submodule.subset_span ⟨_, fun δ => (R δ).toLink,
      Clasper.isUnsignedResolution_singularLinkOfFamily (o := Manifold.Orientation.ofOther o)
        hF.circle_contMDiff hF.velocity_ne_zero hF.eq_iff
        (fun u l hl => isPositiveFrame_ofOther.2 ⟨hdim, hpos u l hl⟩)
        (fun j t => BoundarylessManifold.isInteriorPoint) hRF, rfl⟩, ?_⟩
    refine (domCongr_sum _).trans (Eq.trans (Finset.sum_congr rfl fun δ _ => ?_) hsum.symm)
    rw [type_closedLink (hR δ)]

end Published3.Links
