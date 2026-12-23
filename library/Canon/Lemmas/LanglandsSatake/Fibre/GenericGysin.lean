/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DeRham.ComponentIdempotent
import Canon.Lemmas.LanglandsSatake.Convolution.CodimensionPairing
import Canon.Lemmas.LanglandsSatake.Fibre.GenericClasses
import Canon.Lemmas.LanglandsSatake.Fibre.GysinDegrees
import Canon.Lemmas.LanglandsSatake.Fibre.PointCorepresentability
import Canon.Lemmas.LanglandsSatake.Fibre.SwapSigns

/-!
# Moved Gysin classes at the generic fibre

In the setting of a generic fibre, `π γ = ι h`, let `Γι` and `Γ` be Gysin families of the two
closed immersions: on the part of dimension `m` they have degree `-m`.  Moving a Gysin class of
`ι` by a family of classes by codimension `φ`, which is one family `b` followed, up to signs, by
inverse images of endomorphisms, gives the Gysin class of `γ` of the inverse image along `h` of
the classes followed by one endomorphism for each parity of the degree.

## Main results

* `LanglandsSatake.exists_gradedMap_gysin_comp_eq`
-/

noncomputable section

universe w v v' v'' v₀ u u₁ u₁' u₁'' u₀

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison CategoryTheory.Abelian

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k]

section Sum

variable {C : Type u₁} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {C' : Type u₁'} [Category.{v'} C'] [Abelian C'] [HasExt.{w} C']
  {D : Type u₁''} [Category.{v''} D] [Abelian D] [HasExt.{w} D]
  {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [HasExt.{w} D₀]
  (I : C ⥤ C') [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]
  (F : C' ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D₀ ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (H : C ⥤ D₀) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {O N : C} {O' : C'} {O'' : D} (v : O'' ⟶ F.obj O') (Γι : ∀ i, Ext O' (I.obj O) i)
  (Γ : ∀ i, Ext O'' (G.obj (H.obj O)) i)

/-- When every part of a Gysin class moved by every component of a family is the Gysin class of
an inverse image along periodic endomorphisms, so is the whole moved class. -/
theorem exists_sum_gysin_eq {sT s : Finset ℕ} {p : ℕ → (O ⟶ O)} (hp : ∀ m, p m ≫ p m = p m)
    (hsT : ∑ m ∈ sT, p m = 𝟙 O) {φ : ∀ i, Ext (F.obj (I.obj N)) (G.obj (H.obj N)) i}
    (hs : φ = ∑ n ∈ s, gradedSingle (φ n))
    (hstep : ∀ m n, ∃ c : ℕ → (N ⟶ N), (∀ l, c (l + 2) = c l) ∧ ∀ z : ∀ i, Ext O N i,
      gradedPre v (gradedComp (gradedMap F (gradedComp (gradedPost Γι (I.map (p m)))
          (gradedMap I (gradedPre (p m) z)))) (gradedSingle (φ n))) =
        gradedComp Γ (gradedMap G (gradedMap H
          (fun l => (z l).comp (Ext.mk₀ (c l)) (add_zero l))))) :
    ∃ u : ℕ → (N ⟶ N), (∀ l, u (l + 2) = u l) ∧ ∀ z : ∀ i, Ext O N i,
      gradedPre v (gradedComp (gradedMap F (gradedComp Γι (gradedMap I z))) φ) =
        gradedComp Γ (gradedMap G (gradedMap H
          (fun l => (z l).comp (Ext.mk₀ (u l)) (add_zero l)))) := by
  choose c hc hstep using hstep
  refine ⟨fun l => ∑ i ∈ sT ×ˢ s, c i.1 i.2 l,
    fun l => Finset.sum_congr rfl fun i _ => hc i.1 i.2 l, fun z => ?_⟩
  let Ψ := AddMonoidHom.mk' (fun t : ∀ i, Ext O N i => gradedComp Γ (gradedMap G (gradedMap H t)))
    fun t t' => by rw [gradedMap_add, gradedMap_add, gradedComp_add]
  let M := AddMonoidHom.mk' (fun t : ∀ i, Ext (F.obj (I.obj N)) (G.obj (H.obj N)) i =>
    gradedPre v (gradedComp (gradedMap F (gradedComp Γι (gradedMap I z))) t))
    fun t t' => by rw [gradedComp_add, gradedPre_add]
  have hu : (fun l => (z l).comp (Ext.mk₀ (∑ i ∈ sT ×ˢ s, c i.1 i.2 l)) (add_zero l)) =
      ∑ i ∈ sT ×ˢ s, fun l => (z l).comp (Ext.mk₀ (c i.1 i.2 l)) (add_zero l) := funext fun l => by
    rw [Finset.sum_apply]
    exact map_sum (AddMonoidHom.mk' (fun f : N ⟶ N => (z l).comp (Ext.mk₀ f) (add_zero l))
      fun f f' => by rw [Ext.mk₀_add, Ext.comp_add]) _ _
  change M φ = Ψ _
  rw [hs, map_sum, hu, map_sum, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun n _ => ?_
  let Φ := AddMonoidHom.mk' (fun t : ∀ i, Ext O' (I.obj N) i =>
    gradedPre v (gradedComp (gradedMap F t) (gradedSingle (φ n))))
    fun t t' => by rw [gradedMap_add, add_gradedComp, gradedPre_add]
  change Φ (gradedComp Γι (gradedMap I z)) = _
  rw [gradedComp_gradedMap_eq_sum I hp hsT Γι z, map_sum]
  exact Finset.sum_congr rfl fun m _ => hstep m n z

end Sum

section Parts

variable {X Y : Over (Spec (CommRingCat.of k))}

/-- A smooth map of relative dimension `d` raises dimensions by `d`. -/
theorem preimage_dimensionLocus_le_add (h : X ⟶ Y) {d : ℕ} [SmoothOfRelativeDimension d h.left]
    (m : ℕ) : h.left ⁻¹ᵁ dimensionLocus Y m ≤ dimensionLocus X (d + m) := fun x hx => by
  refine Opens.mem_sSup.2 ⟨h.left ⁻¹ᵁ dimensionLocus Y m, ?_, hx⟩
  change SmoothOfRelativeDimension (d + m) ((h.left ⁻¹ᵁ dimensionLocus Y m).ι ≫ X.hom)
  rw [← Over.w h, ← Category.assoc, ← morphismRestrict_ι, Category.assoc]
  have := smoothOfRelativeDimension_dimensionLocus Y m
  have : SmoothOfRelativeDimension d (h.left ∣_ dimensionLocus Y m) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback
      (isPullback_morphismRestrict h.left _).flip inferInstance
  exact smoothOfRelativeDimension_comp (n := d) (m := m) _ _

/-- The projection of a part of the functions is that of its dimension. -/
theorem clopenProjection_app_structureModule [Smooth X.hom] [CompactSpace X.left] (m : ℕ) :
    (clopenProjection (differentialOperatorSheaf X) (isClosed_dimensionLocus' X m)).app
      (structureModule X) = dimensionProjection X m := by
  classical
  have : QuasiCompact X.hom := (quasiCompact_iff_compactSpace X.hom).2 inferInstance
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le (X := X)
  refine (Category.id_comp _).symm.trans ?_
  change 𝟙 (structureModule X) ≫ _ = _
  rw [← sum_dimensionProjection X (s := insert m s) fun n hn =>
    hs n fun h => hn (Finset.mem_insert_of_mem h), Preadditive.sum_comp,
    Finset.sum_eq_single_of_mem m (Finset.mem_insert_self _ _)]
  · rw [← structureModuleRetraction_sectionsSupportedInι, Category.assoc,
      sectionsSupportedInι_clopenProjection, if_pos rfl]
  · intro n _ hn
    rw [← structureModuleRetraction_sectionsSupportedInι, Category.assoc,
      sectionsSupportedInι_clopenProjection, if_neg (Ne.symm hn), comp_zero]

/-- The parts of the occurring dimensions add up to the identity. -/
theorem exists_sum_clopenProjection_dimensionLocus [Smooth X.hom] [CompactSpace X.left]
    (O : SheafOfModules.{u} (differentialOperatorSheaf X)) : ∃ s : Finset ℕ,
      ∑ m ∈ s, (clopenProjection (differentialOperatorSheaf X)
        (isClosed_dimensionLocus' X m)).app O = 𝟙 O := by
  have : QuasiCompact X.hom := (quasiCompact_iff_compactSpace X.hom).2 inferInstance
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le (X := X)
  have htop : s.sup (dimensionLocus X) = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) x
    refine (Finset.le_sup (f := dimensionLocus X) (b := m) ?_) hm
    by_contra h
    exact Set.notMem_empty x (Opens.coe_bot (α := X.left) ▸ hs m h ▸ hm)
  have htc : IsClosed ((⊤ : X.left.Opens) : Set X.left) := by
    rw [Opens.coe_top]
    exact isClosed_univ
  refine ⟨s, ?_⟩
  rw [← NatTrans.app_sum, sum_clopenProjection s (fun m => isClosed_dimensionLocus' X m)
    (fun i j hij => eq_bot_iff.2 fun x ⟨hi, hj⟩ => (hij (dimensionLocus_unique hi hj)).elim)
    (htop ▸ htc), clopenProjection_congr htop _ htc, clopenProjection_top]
  rfl

/-- A family vanishing outside a finite set is the sum of its components. -/
theorem eq_sum_gradedSingle {C : Type*} [Category C] [Abelian C] [HasExt.{u} C] {A B : C}
    {x : ∀ n, Ext A B n} {s : Finset ℕ} (hs : ∀ n ∉ s, x n = 0) :
    x = ∑ i ∈ s, gradedSingle (x i) :=
  funext fun n => by
    rw [Finset.sum_apply, Finset.sum_eq_single n (fun i _ hi => by
      rw [gradedSingle, dif_neg hi]) (fun hn => by rw [gradedSingle_self, hs n hn]),
      gradedSingle_self]

/-- Families by codimension have finitely many degrees on a quasi-compact source. -/
theorem exists_finset_forall_notMem_eq_zero [Smooth X.hom] [Smooth Y.hom] [CompactSpace X.left]
    (f : X ⟶ Y) {δ : ℕ} {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {x : ∀ n, Ext ((modulePullback f).obj M) L n} (hx : x ∈ codimensionClasses f δ M L) :
    ∃ s : Finset ℕ, ∀ n ∉ s, x n = 0 := by
  refine ⟨((finite_relativeDimensionPart_ne_bot f).preimage
    (f := fun n : ℕ => (δ : ℤ) + n) fun a _ b _ hab => by simpa using hab).toFinset, fun n hn =>
      eq_zero_of_codimensionLocus_eq_bot hx ?_⟩
  rw [codimensionLocus_eq_relativeDimensionPart]
  simpa using hn

end Parts

variable [CharZero k]
  {S T S₀ T₀ : SmoothVariety k} (π : S ⟶ T) (γ : S₀ ⟶ S) (ι : T₀ ⟶ T) (h : S₀ ⟶ T₀)
  [Smooth S.obj.hom] [Smooth T.obj.hom] [Smooth S₀.obj.hom] [Smooth T₀.obj.hom]
  {d : ℕ} [SmoothOfRelativeDimension d h.hom.left]
  [PreservesFiniteLimits (pushforwardDModule γ.hom)]
  [PreservesFiniteColimits (pushforwardDModule γ.hom)]
  [PreservesFiniteLimits (pushforwardDModule ι.hom)]
  [PreservesFiniteColimits (pushforwardDModule ι.hom)]
  [PreservesFiniteLimits (modulePullback π.hom)] [PreservesFiniteColimits (modulePullback π.hom)]
  [PreservesFiniteLimits (modulePullback h.hom)] [PreservesFiniteColimits (modulePullback h.hom)]
  [CompactSpace S.obj.left] [CompactSpace T₀.obj.left]
  {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (q : S₀.obj.left ⟶ Spec (CommRingCat.of K))
  (hq : IsPullback (toSchemeHom h) q T₀.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  {O N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
  (hO : IsHolonomicDModule O)
  (hcentral : ∀ a : O ⟶ O,
    ∃ θ : 𝟭 (SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)) ⟶ 𝟭 _, θ.app O = a)
  {O' : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
  {Γι : ∀ c, Ext O' ((pushforwardDModule ι.hom).obj O) c}
  (hι : ∀ m : ℕ, gradedPost Γι ((pushforwardDModule ι.hom).map ((clopenProjection
    (differentialOperatorSheaf T₀.obj) (isClosed_dimensionLocus' T₀.obj m)).app O)) ∈
      degreeClasses (-(m : ℤ)) O' ((pushforwardDModule ι.hom).obj O))
  {O'' : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
  (v : O'' ⟶ (modulePullback π.hom).obj O')
  {Γ : ∀ c, Ext O'' ((pushforwardDModule γ.hom).obj ((modulePullback h.hom).obj O)) c}
  (hΓ : ∀ m : ℕ, gradedPost Γ ((pushforwardDModule γ.hom).map ((clopenProjection
    (differentialOperatorSheaf S₀.obj) (isClosed_dimensionLocus' S₀.obj m)).app
      ((modulePullback h.hom).obj O))) ∈ degreeClasses (-(m : ℤ)) O''
        ((pushforwardDModule γ.hom).obj ((modulePullback h.hom).obj O)))
  (hsurj : ∀ x : ∀ c, Ext O'' ((pushforwardDModule γ.hom).obj ((modulePullback h.hom).obj O)) c,
    ∃ w, gradedComp Γ (gradedMap (pushforwardDModule γ.hom) w) = x)
  {b : ∀ i, Ext ((modulePullback π.hom).obj ((pushforwardDModule ι.hom).obj O))
    ((pushforwardDModule γ.hom).obj ((modulePullback h.hom).obj O)) i}
  (hb : b ∈ codimensionClasses π.hom d ((pushforwardDModule ι.hom).obj O)
    ((pushforwardDModule γ.hom).obj ((modulePullback h.hom).obj O)))

set_option maxHeartbeats 800000 in
omit [PreservesFiniteLimits (pushforwardDModule ι.hom)]
  [PreservesFiniteColimits (pushforwardDModule ι.hom)] [CompactSpace S.obj.left]
  [CompactSpace T₀.obj.left] in
include ε q hq hO hι hΓ hsurj hb in
/-- Following a class of the part of dimension `m` by one of `b` gives the Gysin family followed
by an inverse image of a map, on the classes preceded by the projection of that part. -/
theorem exists_gradedPre_gysin_part_eq (m n : ℕ) :
    ∃ a : O ⟶ O, ∀ t : ∀ i, Ext O N i,
      gradedComp (gradedPre v (gradedComp (gradedMap (modulePullback π.hom)
          (gradedPost Γι ((pushforwardDModule ι.hom).map ((clopenProjection
            (differentialOperatorSheaf T₀.obj) (isClosed_dimensionLocus' T₀.obj m)).app O))))
          (gradedSingle (b n))))
        (gradedMap (pushforwardDModule γ.hom) (gradedMap (modulePullback h.hom)
          (gradedPre (show O ⟶ O from (clopenProjection (differentialOperatorSheaf T₀.obj)
            (isClosed_dimensionLocus' T₀.obj m)).app O) t))) =
        gradedComp Γ (gradedMap (pushforwardDModule γ.hom)
          (gradedMap (modulePullback h.hom) (gradedPre a t))) := by
  let p : O ⟶ O := (clopenProjection _ (isClosed_dimensionLocus' T₀.obj m)).app O
  let c' := gradedPre v (gradedComp (gradedMap (modulePullback π.hom)
    (gradedPost Γι ((pushforwardDModule ι.hom).map p))) (gradedSingle (b n)))
  have hc' : c' ∈ degreeClasses (-(m : ℤ) - d) O''
      ((pushforwardDModule γ.hom).obj ((modulePullback h.hom).obj O)) := by
    rw [mem_degreeClasses_iff, degreeProjection_gradedPre,
      degreeProjection_pullback_comp π.hom (gradedSingle_mem_codimensionClasses hb n),
      mem_degreeClasses_iff.1 (hι m)]
  -- the part of dimension `m` of the target lives in dimension `d + m`
  let V := h.hom.left ⁻¹ᵁ dimensionLocus T₀.obj m
  have hV : IsClosed (V : Set S₀.obj.left) :=
    (isClosed_dimensionLocus' T₀.obj m).preimage h.hom.left.continuous
  let qV : (modulePullback h.hom).obj O ⟶ (modulePullback h.hom).obj O :=
    (clopenProjection (differentialOperatorSheaf S₀.obj) hV).app ((modulePullback h.hom).obj O)
  have hpV : (modulePullback h.hom).map p = qV :=
    sheafTensorOnSheaves_map_clopenProjection (transferBimodule h.hom)
      (isClosed_dimensionLocus' T₀.obj m) hV O
  have hqq : qV ≫ qV = qV := by
    simp only [qV, ← NatTrans.comp_app, clopenProjection_comp]
    rw [clopenProjection_congr (inf_idem _) _ hV]
  have hle : V ⊓ dimensionLocus S₀.obj (d + m) = V :=
    inf_eq_left.2 (preimage_dimensionLocus_le_add h.hom m)
  have hΓV : gradedPost Γ ((pushforwardDModule γ.hom).map qV) ∈
      degreeClasses (-(m : ℤ) - d) O''
        ((pushforwardDModule γ.hom).obj ((modulePullback h.hom).obj O)) := by
    have e : (clopenProjection (differentialOperatorSheaf S₀.obj)
        (isClosed_dimensionLocus' S₀.obj (d + m))).app ((modulePullback h.hom).obj O) ≫
          qV = qV := by
      simp only [qV, ← NatTrans.comp_app, clopenProjection_comp]
      rw [clopenProjection_congr ((inf_comm _ _).trans hle) _ hV]
    rw [← e, Functor.map_comp, ← gradedPost_gradedPost, mem_degreeClasses_iff,
      degreeProjection_gradedPost, show -(m : ℤ) - d = -((d + m : ℕ) : ℤ) by push_cast; ring]
    exact congrArg (gradedPost · _) (mem_degreeClasses_iff.1 (hΓ (d + m)))
  let c'' := gradedPost c' ((pushforwardDModule γ.hom).map qV)
  have hc'' : c'' ∈ degreeClasses (-(m : ℤ) - d) O''
      ((pushforwardDModule γ.hom).obj ((modulePullback h.hom).obj O)) := by
    rw [mem_degreeClasses_iff, degreeProjection_gradedPost, mem_degreeClasses_iff.1 hc']
  obtain ⟨w₀, hw₀⟩ := hsurj c''
  obtain ⟨a, -, ha⟩ := exists_eq_gradedPost_map_of_mem_degreeClasses (pushforwardDModule γ.hom) hV
    hΓV hc'' (by
      change gradedPost (gradedPost c' _) ((pushforwardDModule γ.hom).map qV) = _
      rw [gradedPost_gradedPost, ← Functor.map_comp, hqq]) hw₀
  obtain ⟨a₀, rfl⟩ := (bijective_map_transferPullback h.hom d ε q hq O hO.1.1).2 a
  exact ⟨a₀, fun t => gradedComp_gradedMap_gradedPre_eq (pushforwardDModule γ.hom)
    (modulePullback h.hom) (hpV.symm ▸ ha) t⟩

variable {φ : ∀ i, Ext ((modulePullback π.hom).obj ((pushforwardDModule ι.hom).obj N))
    ((pushforwardDModule γ.hom).obj ((modulePullback h.hom).obj N)) i}
  (hφ : φ ∈ codimensionClasses π.hom d ((pushforwardDModule ι.hom).obj N)
    ((pushforwardDModule γ.hom).obj ((modulePullback h.hom).obj N)))
  (g : ℕ → (N ⟶ N))
  (htr : ∀ (n m : ℕ) (y : Ext O N m) (l : ℕ) (hl : m + n = l),
    ((y.mapExactFunctor (pushforwardDModule ι.hom)).mapExactFunctor
      (modulePullback π.hom)).comp (φ n) hl =
    ((-1 : ℤ) ^ (n * m)) • (b n).comp (((y.comp (Ext.mk₀ (g n)) (add_zero m)).mapExactFunctor
      (modulePullback h.hom)).mapExactFunctor (pushforwardDModule γ.hom))
        (show n + m = l by omega))

set_option maxHeartbeats 800000 in
omit [CompactSpace S.obj.left] [CompactSpace T₀.obj.left] in
include ε q hq hO hcentral hι hΓ hsurj hb htr in
/-- The Gysin classes of the part of dimension `m`, moved by the component of degree `n` of the
family, are Gysin classes of inverse images. -/
theorem exists_gradedPre_gysin_step_eq (m n : ℕ) :
    ∃ c : ℕ → (N ⟶ N), (∀ l, c (l + 2) = c l) ∧ ∀ z : ∀ i, Ext O N i,
      gradedPre v (gradedComp (gradedMap (modulePullback π.hom)
          (gradedComp (gradedPost Γι ((pushforwardDModule ι.hom).map ((clopenProjection
              (differentialOperatorSheaf T₀.obj) (isClosed_dimensionLocus' T₀.obj m)).app O)))
            (gradedMap (pushforwardDModule ι.hom) (gradedPre (show O ⟶ O from (clopenProjection
              (differentialOperatorSheaf T₀.obj) (isClosed_dimensionLocus' T₀.obj m)).app O) z))))
          (gradedSingle (φ n))) =
        gradedComp Γ (gradedMap (pushforwardDModule γ.hom) (gradedMap (modulePullback h.hom)
          (fun l => (z l).comp (Ext.mk₀ (c l)) (add_zero l)))) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf T₀.obj)
  let p : O ⟶ O := (clopenProjection _ (isClosed_dimensionLocus' T₀.obj m)).app O
  obtain ⟨a, ha⟩ := exists_gradedPre_gysin_part_eq (N := N) π γ ι h ε q hq hO hι v hΓ hsurj hb m n
  obtain ⟨θ, hθ⟩ := hcentral a
  let c : ℕ → (N ⟶ N) := fun l => ((-1 : ℤ) ^ (n * l)) • (g n ≫ θ.app N)
  refine ⟨c, fun l => ?_, fun z => ?_⟩
  · simp only [c, Nat.mul_add, pow_add, pow_mul' _ n 2, neg_one_sq, one_pow, mul_one]
  let tw : (∀ i, Ext O N i) → ∀ i, Ext O N i := fun y i =>
    ((-1 : ℤ) ^ (n * i)) • (y i).comp (Ext.mk₀ (g n)) (add_zero i)
  have e₁ : gradedComp (gradedMap (modulePullback π.hom)
        (gradedMap (pushforwardDModule ι.hom) (gradedPre p z))) (gradedSingle (φ n)) =
      gradedComp (gradedSingle (b n)) (gradedMap (pushforwardDModule γ.hom)
        (gradedMap (modulePullback h.hom) (tw (gradedPre p z)))) :=
    gradedComp_gradedSingle_eq_of_forall (modulePullback π.hom) (pushforwardDModule γ.hom)
      (φ n) (b n) (gradedMap (pushforwardDModule ι.hom) (gradedPre p z))
      (gradedMap (modulePullback h.hom) (tw (gradedPre p z))) fun i l hl =>
        (htr n i (gradedPre p z i) l hl).trans
          (map_zsmul (AddMonoidHom.mk' (fun t : Ext O N i => (b n).comp
            ((t.mapExactFunctor (modulePullback h.hom)).mapExactFunctor
              (pushforwardDModule γ.hom)) (show n + i = l by omega)) fun t t' => by
                simp [Ext.mapExactFunctor_add]) _ _).symm
  have e₂ : tw (gradedPre p z) = gradedPre p (tw z) := funext fun i => by
    simp only [tw, gradedPre, comp_zsmul, Ext.comp_assoc_of_third_deg_zero]
  have e₃ : gradedPre a (tw z) =
      fun l => (z l).comp (Ext.mk₀ (c l)) (add_zero l) := funext fun i => by
    have hy := ExtExternal.mapExactFunctor_naturality θ
      ((z i).comp (Ext.mk₀ (g n)) (add_zero i))
    rw [mapExactFunctor_id_of_enoughInjectives, hθ] at hy
    simp only [tw, c, gradedPre, comp_zsmul, mk₀_zsmul, ← Ext.mk₀_comp_mk₀]
    rw [← Ext.comp_assoc_of_second_deg_zero]
    exact congrArg (((-1 : ℤ) ^ (n * i)) • ·) hy.symm
  rw [gradedMap_gradedComp, gradedComp_assoc, e₁, e₂, ← gradedComp_assoc, ← gradedPre_gradedComp,
    ← e₃]
  exact ha (tw z)

set_option maxHeartbeats 800000 in
include ε q hq hO hcentral hι hΓ hsurj hb hφ htr in
/-- **Moved Gysin classes are Gysin classes of inverse images**, along one endomorphism of the
module for each parity of the degree. -/
theorem exists_gradedMap_gysin_comp_eq :
    ∃ u : ℕ → (N ⟶ N), (∀ l, u (l + 2) = u l) ∧ ∀ z : ∀ i, Ext O N i,
      gradedPre v (gradedComp (gradedMap (modulePullback π.hom)
          (gradedComp Γι (gradedMap (pushforwardDModule ι.hom) z))) φ) =
        gradedComp Γ (gradedMap (pushforwardDModule γ.hom) (gradedMap (modulePullback h.hom)
          (fun l => (z l).comp (Ext.mk₀ (u l)) (add_zero l)))) := by
  obtain ⟨sT, hsT⟩ := exists_sum_clopenProjection_dimensionLocus (X := T₀.obj) O
  obtain ⟨s, hs⟩ := exists_finset_forall_notMem_eq_zero π.hom hφ
  let p : ℕ → (O ⟶ O) := fun m =>
    (clopenProjection _ (isClosed_dimensionLocus' T₀.obj m)).app O
  have hp : ∀ m, p m ≫ p m = p m := fun m => by
    simp only [p, ← NatTrans.comp_app, clopenProjection_comp]
    rw [clopenProjection_congr (inf_idem _) _ (isClosed_dimensionLocus' T₀.obj m)]
  exact exists_sum_gysin_eq (pushforwardDModule ι.hom) (modulePullback π.hom)
    (pushforwardDModule γ.hom) (modulePullback h.hom) v Γι Γ hp hsT (eq_sum_gradedSingle hs)
    fun m n => exists_gradedPre_gysin_step_eq π γ ι h ε q hq hO hcentral hι v hΓ hsurj hb g htr m n

end LanglandsSatake

end
