import Canon.Lemmas.LanglandsSpectral.RK1.FormalSection.AdditiveSection
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.AffinePoints
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.FormalSection

/-!
# Formal sections from first order sections

A torsor of the multiplicative group on `A × V` with an addition and a first order section at the
unit has exactly one formal section with the values of the first order section: over the opens of
parameters with lifts there are additive sections, and they agree on the overlaps, so at every
point close to the unit they glue to one.

See more: Rothstein, *Sheaves with connection on abelian varieties*, §2; Laumon,
*Transformation de Fourier généralisée*, §2.

## Main results

* `LanglandsSpectral.exists_formalSection`: existence.
* `LanglandsSpectral.formalSection_map_eq`: uniqueness.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace DeRhamCrystal
open AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj DualNumber

namespace LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {A V : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A]
  {B : Type u} [CommRing B] [Algebra k B] [IsNoetherianRing B] {χ : UnitChart A B} {n : ℕ}
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {e₀ : V ⟶ E.tot} {F : TangentFrame χ n}
  {q : FirstOrderSection E e₀ F} {Φ : E.Addition e₀}

omit [CharZero k] [IsAlgClosed k] [IsAbelianVariety A] [IsCommMonObj A] [IsNoetherianRing B] in
/-- A formal section is a lift of the points close to `1` over all parameters. -/
def nearSectionOfFormal (S : Φ.FormalSection) : E.NearSection e₀ ⊤ where
  map t v _ := S.map t.1 v (isClose_closeUnit t)
  map_proj _ _ _ := S.map_proj _ _ _
  comp_map φ _ _ _ _ := S.comp_map φ _ _ _
  map_one v _ := S.map_one v _

omit [IsAlgClosed k] [IsAbelianVariety A] in
/-- **A formal section with given values at the tangent vectors is unique.** -/
theorem formalSection_map_eq (S S' : Φ.FormalSection)
    (hS : ∀ (i : Fin n) {T : Type u} [CommRing T] [Algebra k T] (v) (h),
      S.map (F.point T i).1 (constPoint v) h = q.map i v)
    (hS' : ∀ (i : Fin n) {T : Type u} [CommRing T] [Algebra k T] (v) (h),
      S'.map (F.point T i).1 (constPoint v) h = q.map i v)
    {T : Type u} [CommRing T] [Algebra k T] (t : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) (h : IsClose t 1) :
    S.map t v h = S'.map t v h := by
  let P : ∀ R : Φ.FormalSection, (∀ (i : Fin n) {T : Type u} [CommRing T] [Algebra k T] (v) (h),
      R.map (F.point T i).1 (constPoint v) h = q.map i v) → AdditiveSection q Φ ⊤ := fun R hR =>
    { toNearSection := nearSectionOfFormal R
      map_mul := fun a b v hv hadd => R.map_mul _ _ _ (isClose_closeUnit a)
          (isClose_closeUnit b) hadd
      map_point := fun i _ _ _ v hv => hR i v _ }
  exact (P S hS).map_eq (O := ⊤) (T := T) v (fun _ => trivial) (P S' hS') ⟨t, mem_closeUnit h⟩
    fun _ => trivial

variable {O : V.left → V.left.Opens}

omit [CharZero k] [IsAlgClosed k] [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A]
  [IsNoetherianRing B] in
/-- Points over an algebra are equal if they are equal over every algebra over it whose parameter
lies in a member of the cover. -/
theorem hom_ext_parameterCover (hO : ∀ z, z ∈ O z) {T : Type u} [CommRing T] [Algebra k T]
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V)
    {Y : Over (Spec (CommRingCat.of k))} {f g : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Y}
    (h : ∀ (T' : Type u) [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T') (z : V.left),
      (∀ x, (algHomEquivSpec φ ≫ v).left x ∈ O z) →
        algHomEquivSpec φ ≫ f = algHomEquivSpec φ ≫ g) : f = g := by
  let U : V.left → ((Spec (.of T)).asOver (Spec (.of k))).left.Opens := fun z => v.left ⁻¹ᵁ O z
  refine openOver_hom_ext (U := U)
    (top_le_iff.1 fun x _ => Opens.mem_iSup.2 ⟨v.left x, hO (v.left x)⟩) fun z =>
      hom_ext_affinePoints fun T' _ _ w => ?_
  obtain ⟨φ, hφ⟩ := algHomEquivSpec.surjective (w ≫ openι (U z))
  rw [← Category.assoc, ← Category.assoc, ← hφ]
  refine h T' φ z fun x => ?_
  rw [hφ]
  exact (Scheme.Opens.ι_preimage_self (U z)).ge (Set.mem_univ (w.left x))

omit [IsAlgClosed k] [IsAbelianVariety A] in
/-- **Additive sections over a cover glue** at each point close to `1` and parameter. -/
theorem exists_glued_point (hO : ∀ z, z ∈ O z) (P : ∀ z, AdditiveSection q Φ (O z))
    {T : Type u} [CommRing T] [Algebra k T] (t : closeUnit A T)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V) :
    ∃ p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot, ∀ (T' : Type u) [CommRing T']
      [Algebra k T'] (φ : T →ₐ[k] T') (z : V.left)
      (hz : ∀ x, (algHomEquivSpec φ ≫ v).left x ∈ O z),
      algHomEquivSpec φ ≫ p = (P z).map (pullClose φ t) (algHomEquivSpec φ ≫ v) hz := by
  let U : V.left → ((Spec (.of T)).asOver (Spec (.of k))).left.Opens := fun z => v.left ⁻¹ᵁ O z
  have hU : IsOpenCover U := top_le_iff.1 fun x _ => Opens.mem_iSup.2 ⟨v.left x, hO (v.left x)⟩
  have hmem : ∀ (z : V.left) (T' : Type u) [CommRing T'] [Algebra k T']
      (w : (Spec (.of T')).asOver (Spec (.of k)) ⟶ openOver (U z)) x,
      (algHomEquivSpec (algHomEquivSpec.symm (w ≫ openι (U z))) ≫ v).left x ∈ O z := by
    intro z T' _ _ w x
    rw [Equiv.apply_symm_apply]
    exact (Scheme.Opens.ι_preimage_self (U z)).ge (Set.mem_univ (w.left x))
  choose m hm using fun z => exists_hom_affinePoints (W := openOver (U z)) (Z := E.tot)
    (fun T' _ _ w => (P z).map (pullClose (algHomEquivSpec.symm (w ≫ openι (U z))) t)
      (algHomEquivSpec (algHomEquivSpec.symm (w ≫ openι (U z))) ≫ v) (hmem z T' w))
    (fun {T' T''} _ _ _ _ ψ w => by
      have e : algHomEquivSpec.symm ((algHomEquivSpec ψ ≫ w) ≫ openι (U z)) =
          ψ.comp (algHomEquivSpec.symm (w ≫ openι (U z))) := by
        rw [Equiv.symm_apply_eq, algHomEquivSpec_comp, Equiv.apply_symm_apply, Category.assoc]
      rw [(P z).comp_map ψ _ _ _ fun x => hmem z T' w _]
      refine (P z).map_congr (Subtype.ext ?_) ?_ _ _
      · change algHomEquivSpec ψ ≫ algHomEquivSpec _ ≫ t.1 = algHomEquivSpec _ ≫ t.1
        rw [e, algHomEquivSpec_comp_assoc]
      · rw [e, algHomEquivSpec_comp_assoc])
  obtain ⟨p, hp, -⟩ := existsUnique_openOver_glue hU m fun i j Z a b hab =>
    hom_ext_affinePoints fun T' _ _ c => by
      rw [← Category.assoc, ← Category.assoc, hm, hm]
      have e : algHomEquivSpec.symm ((c ≫ b) ≫ openι (U j)) =
          algHomEquivSpec.symm ((c ≫ a) ≫ openι (U i)) := by
        rw [Category.assoc, Category.assoc, hab]
      refine ((P i).map_eq _ (hmem i T' (c ≫ a)) (P j) _ ?_).trans
        ((P j).map_congr (by rw [e]) (by rw [e]) _ _)
      intro x
      rw [← e]
      exact hmem j T' (c ≫ b) x
  refine ⟨p, fun T' _ _ φ z hz => ?_⟩
  obtain ⟨w, hw, -⟩ := openOver_lift (U z) (algHomEquivSpec φ) (by
    rintro _ ⟨x, rfl⟩
    exact hz x)
  refine (congrArg (· ≫ p) hw.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (w ≫ ·) (hp z)).trans ((hm z T' w).trans ?_)))
  have e : algHomEquivSpec.symm (w ≫ openι (U z)) = φ := by rw [hw, Equiv.symm_apply_apply]
  exact (P z).map_congr (by rw [e]) (by rw [e]) _ _

omit [IsAlgClosed k] [IsAbelianVariety A] [IsCommMonObj A] [IsNoetherianRing B] [CharZero k] in
/-- A map out of the dual numbers factors through the dual numbers of its target. -/
theorem comp_dualNumberMap_eq {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T']
    [Algebra k T'] (φ : T[ε] →ₐ[k] T') :
    ∃ ev : T'[ε] →ₐ[k] T',
      ev.comp (dualNumberMap (φ.comp (TrivSqZeroExt.inlAlgHom k T T))) = φ := by
  refine ⟨DualNumber.lift ⟨(AlgHom.id k T', φ ε), by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero], fun _ => Commute.all _ _⟩,
      DualNumber.algHom_ext' (AlgHom.ext fun a => ?_) (LinearMap.ext fun a => ?_)⟩
  · simp [dualNumberMap]
  · simp [dualNumberMap, DualNumber.lift_apply_apply, ← map_mul,
      ← TrivSqZeroExt.inl_mul_eq_smul]

variable (q Φ) in
/-- **A first order section extends to a formal section.** -/
theorem exists_formalSection (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V)) :
    ∃ S : Φ.FormalSection, ∀ (i : Fin n) {T : Type u} [CommRing T] [Algebra k T] (v) (h),
      S.map (F.point T i).1 (constPoint v) h = q.map i v := by
  obtain ⟨O, hO⟩ := SchemeTorsor.exists_nearSectionCover (E := E) he₀
  have hmemO : ∀ z, z ∈ O z := fun z => (hO z).1
  let P : ∀ z, AdditiveSection q Φ (O z) := fun z =>
    (exists_additiveSection q (hO z).2.2.some Φ he₀).some
  choose p hp using fun (T : Type u) (_ : CommRing T) (_ : Algebra k T) =>
    exists_glued_point (T := T) hmemO P
  refine ⟨{
    map := fun {T} _ _ t v h => p T _ _ ⟨t, mem_closeUnit h⟩ v
    map_proj := fun {T} _ _ t v h => hom_ext_parameterCover hmemO v fun T' _ _ φ z hz => ?_
    comp_map := fun {T T'} _ _ _ _ ψ t v h => hom_ext_parameterCover hmemO (algHomEquivSpec ψ ≫ v)
      fun T'' _ _ φ z hz => ?_
    map_one := fun {T} _ _ v h => hom_ext_parameterCover hmemO v fun T' _ _ φ z hz => ?_
    map_mul := fun {T} _ _ t t' v h h' hadd => hom_ext_parameterCover hmemO v fun T' _ _ φ z hz =>
        ?_ }, ?_⟩
  · rw [← Category.assoc, hp T _ _ _ v T' φ z hz, (P z).map_proj, comp_lift]
    rfl
  · rw [hp T' _ _ _ _ T'' φ z hz, ← algHomEquivSpec_comp_assoc φ ψ]
    have hz' : ∀ x, (algHomEquivSpec (φ.comp ψ) ≫ v).left x ∈ O z := by
      rw [algHomEquivSpec_comp_assoc]
      exact hz
    rw [hp T _ _ _ v T'' (φ.comp ψ) z hz']
    exact (P z).map_congr (Subtype.ext (algHomEquivSpec_comp_assoc φ ψ t))
      (algHomEquivSpec_comp_assoc φ ψ v) _ _
  · rw [hp T _ _ _ v T' φ z hz]
    refine ((P z).map_congr (map_one (pullClose φ)) rfl _ hz).trans ?_
    rw [(P z).map_one, Category.assoc]
  · rw [hp T _ _ _ v T' φ z hz, Φ.comp_add]
    have e : pullClose φ ⟨t * t', mem_closeUnit (by simpa only [mul_one] using h.mul h')⟩ =
        pullClose φ ⟨t, mem_closeUnit h⟩ * pullClose φ ⟨t', mem_closeUnit h'⟩ :=
      Subtype.ext (MonObj.comp_mul _ _ _)
    refine ((P z).map_congr e rfl hz hz).trans (((P z).map_mul _ _ _ hz
      ((P z).addable _ _ _ hz)).trans ?_)
    exact Φ.add_congr (hp T _ _ _ v T' φ z hz).symm (hp T _ _ _ v T' φ z hz).symm _ _
  · intro i T _ _ v h
    refine hom_ext_parameterCover hmemO (constPoint v) fun T' _ _ φ z hz => ?_
    rw [hp T[ε] _ _ _ _ T' φ z hz]
    let ψ : T →ₐ[k] T' := φ.comp (TrivSqZeroExt.inlAlgHom k T T)
    obtain ⟨ev, hφ⟩ := comp_dualNumberMap_eq φ
    have hzψ : ∀ x, (algHomEquivSpec ψ ≫ v).left x ∈ O z := by
      rw [show algHomEquivSpec ψ ≫ v = algHomEquivSpec φ ≫ constPoint v from
        algHomEquivSpec_comp_assoc φ _ v]
      exact hz
    have hz' : ∀ x, (constPoint (algHomEquivSpec ψ ≫ v)).left x ∈ O z := constPoint_mem _ hzψ
    have h2 : algHomEquivSpec φ ≫ q.map i v =
        algHomEquivSpec ev ≫ q.map i (algHomEquivSpec ψ ≫ v) := by
      rw [← q.comp_map i ψ v, ← algHomEquivSpec_comp_assoc, hφ]
    rw [h2, ← (P z).map_point i (algHomEquivSpec ψ ≫ v) hz',
      (P z).comp_map ev _ _ hz' fun x => hz' _]
    refine (P z).map_congr ?_ ?_ _ _
    · rw [← F.pullClose_point ψ i]
      refine Subtype.ext ?_
      change algHomEquivSpec φ ≫ (F.point T i).1 = algHomEquivSpec ev ≫ algHomEquivSpec _ ≫ _
      rw [← algHomEquivSpec_comp_assoc, hφ]
    · rw [← comp_constPoint]
      refine Eq.trans ?_ (algHomEquivSpec_comp_assoc _ _ _)
      rw [hφ]

end LanglandsSpectral

end
