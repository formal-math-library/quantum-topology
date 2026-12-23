/-
Lemmas only: the peripheral system in the categories of local systems.
-/
import Canon.Lemmas.Knot.ConormalSheaf.FibreFunctor
import Canon.Lemmas.Knot.ConormalSheaf.FixedPart
import Canon.Lemmas.ModuleCat.FibreFunctor
import Canon.Lemmas.Tame.Laurent
import Mathlib.RepresentationTheory.Rep.Iso

/-!
# The peripheral system in the categories of local systems

Let `G` be a group with unique products and `μ` an element that generates a complement of the
commutator subgroup, and let `l` commute with `μ`; so it is for the group of a knot with its
meridian and longitude.  Over a field with one unit the representations of `G`, those of `ℤ` and
the invariants of `μ`, on which `ℤ` acts by `l`, determine the pair of `μ` and `l` up to
conjugation and signs: the invariants of `μ` in the permutation representation on `G / ⟨μ⟩` go to
those of another element by a unit of the group ring of the commutator subgroup, and such a unit
is an element of the group.

## Main result

* `Knot.ConormalSheaf.exists_mulEquiv_of_equivalence`
-/

open CategoryTheory

noncomputable section

namespace Knot.ConormalSheaf

variable {k : Type} [Field k]

/-- An equivalence of the representations of `ℤ` keeps the vector spaces. -/
private theorem nonempty_forget_iso [Subsingleton kˣ]
    (F : Rep.{0} k (Multiplicative ℤ) ⥤ Rep.{0} k (Multiplicative ℤ))
    [F.IsEquivalence] : Nonempty (F ⋙ forget₂ (Rep.{0} k _) (ModuleCat k) ≅
      forget₂ (Rep.{0} k (Multiplicative ℤ)) (ModuleCat k)) := by
  let R := MonoidAlgebra k (Multiplicative ℤ)
  have := Skein.isPrincipalIdealRing_laurentPolynomial k
  have : IsPrincipalIdealRing R := IsPrincipalIdealRing.of_surjective
    (AddMonoidAlgebra.toMultiplicative k ℤ) (AddMonoidAlgebra.toMultiplicative k ℤ).surjective
  obtain ⟨β⟩ := ModuleCat.nonempty_forget_iso (R := R) (S := R)
    (Rep.ofModuleMonoidAlgebra ⋙ F ⋙ Rep.toModuleMonoidAlgebra)
  let γ : F ⋙ forget₂ (Rep.{0} k _) (ModuleCat k) ⋙ forget₂ (ModuleCat k) AddCommGrpCat ≅
      forget₂ (Rep.{0} k (Multiplicative ℤ)) (ModuleCat k) ⋙ forget₂ (ModuleCat k) AddCommGrpCat :=
    Functor.isoWhiskerRight Rep.equivalenceModuleMonoidAlgebra.unitIso
      (F ⋙ forget₂ (Rep.{0} k _) (ModuleCat k) ⋙ forget₂ (ModuleCat k) AddCommGrpCat) ≪≫
      Functor.isoWhiskerLeft Rep.toModuleMonoidAlgebra β
  have hk (r : k) : r = 0 ∨ r = 1 := or_iff_not_imp_left.2 fun h =>
    congrArg Units.val (Subsingleton.elim (Units.mk0 r h) 1)
  refine ⟨NatIso.ofComponents (fun N => LinearEquiv.toModuleIso
    { (γ.app N).addCommGroupIsoToAddEquiv with map_smul' := fun r x => ?_ }) fun f => ?_⟩
  · obtain rfl | rfl := hk r
    · rw [zero_smul, map_zero, zero_smul]
      exact map_zero _
    · rw [one_smul, map_one, one_smul]
  · ext x
    exact ConcreteCategory.congr_hom (γ.hom.naturality f) x

variable {G : Type} [Group G] {μ : G}

/-- An invariant of `μ` is the value of a morphism at the class of `1`. -/
private theorem exists_hom {W : Rep.{0} k G} {w : W} (hw : W.ρ μ w = w) :
    ∃ f : Rep.ofMulAction k G (G ⧸ Subgroup.zpowers μ) ⟶ W,
      ∀ g : G, f (.single (g : G ⧸ _) 1) = W.ρ g w := by
  have hw' : W.ρ μ⁻¹ w = w := by
    simpa using congrArg (W.ρ μ⁻¹) hw.symm
  have h1 (n : ℤ) : W.ρ (μ ^ n) w = w := by
    induction n with
    | zero => simp
    | succ n ih => rw [zpow_add_one, map_mul, Module.End.mul_apply, hw, ih]
    | pred n ih => rw [zpow_sub_one, map_mul, Module.End.mul_apply, hw', ih]
  let q : G ⧸ Subgroup.zpowers μ → W := Quotient.lift (fun g => W.ρ g w) fun g g' hg => by
    obtain ⟨n, hn⟩ := QuotientGroup.leftRel_apply.1 hg
    simp [eq_mul_of_inv_mul_eq hn.symm, h1]
  have hq (g : G) : q g = W.ρ g w := rfl
  refine ⟨Rep.ofHom ⟨Finsupp.lift W k _ q ∘ₗ (MonoidAlgebra.coeffLinearEquiv _).toLinearMap,
    fun g => ?_⟩, fun g => ?_⟩
  · ext x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    simp [hq]
  · simp [hq]

/-- When `μ` generates a complement of the commutator subgroup, the class of `1` is free over that
subgroup. -/
private theorem bijective_asAlgebraHom (hμ : Subgroup.zpowers μ ⊔ commutator G = ⊤)
    (hμ₀ : ∀ n : ℤ, μ ^ n ∈ commutator G → n = 0) :
    Function.Bijective fun a : MonoidAlgebra k (commutator G) => Representation.asAlgebraHom
      ((Rep.ofMulAction k G (G ⧸ Subgroup.zpowers μ)).ρ.comp (commutator G).subtype) a
        (.single ((1 : G) : G ⧸ Subgroup.zpowers μ) 1) := by
  let q : commutator G → G ⧸ Subgroup.zpowers μ := fun c => ((c : G) : G ⧸ _)
  have h1 (a : MonoidAlgebra k (commutator G)) : Representation.asAlgebraHom
      ((Rep.ofMulAction k G (G ⧸ Subgroup.zpowers μ)).ρ.comp (commutator G).subtype) a
        (.single ((1 : G) : G ⧸ Subgroup.zpowers μ) 1) = MonoidAlgebra.mapDomain q a := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, MonoidAlgebra.mapDomain_add]
    | single c r => simp [q]
  simp only [h1]
  have hq : Function.Bijective q := by
    refine ⟨fun c c' hc => Subtype.ext ?_, fun x => ?_⟩
    · obtain ⟨n, hn⟩ := QuotientGroup.eq.1 hc
      have h2 := hμ₀ n (by simpa [hn] using (c⁻¹ * c').2)
      subst h2
      exact (inv_mul_eq_one.1 (by simpa using hn.symm))
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨c, hc, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_left.1
        (show g ∈ commutator G ⊔ Subgroup.zpowers μ by rw [sup_comm, hμ]; trivial)
      exact ⟨⟨c, hc⟩, QuotientGroup.eq.2 (by simpa using hy)⟩
  refine ⟨MonoidAlgebra.mapDomain_injective hq.1, fun x => ?_⟩
  obtain ⟨y, hy⟩ := Finsupp.mapDomain_surjective hq.2 x.coeff
  exact ⟨.ofCoeff y, MonoidAlgebra.coeff_injective hy⟩

/-- A natural map from the invariants of `μ` onto those of `μ₁` is the action of an element that
conjugates the two. -/
private theorem exists_conj [Subsingleton kˣ] [UniqueProds G] {l μ₁ l₁ : G} (h : Commute μ l)
    (hμ : Subgroup.zpowers μ ⊔ commutator G = ⊤) (hμ₀ : ∀ n : ℤ, μ ^ n ∈ commutator G → n = 0)
    (hl : l ∈ commutator G) (hμ₁ : Subgroup.zpowers μ₁ ⊔ commutator G = ⊤)
    (hμ₂ : ∀ n : ℤ, μ₁ ^ n ∈ commutator G → n = 0) (hl₁ : l₁ ∈ commutator G)
    (γ : ∀ V : Rep.{0} k G, (fixedPart k h).obj V → V)
    (hγ₁ : ∀ {V W : Rep.{0} k G} (f : V ⟶ W) v, γ W ((fixedPart k h).map f v) = f (γ V v))
    (hγ₂ : ∀ V v, V.ρ μ₁ (γ V v) = γ V v) (hγ₃ : ∀ V w, V.ρ μ₁ w = w → ∃ v, γ V v = w)
    (hγ₄ : ∀ V v, γ V (((fixedPart k h).obj V).ρ (.ofAdd 1) v) = V.ρ l₁ (γ V v)) :
    ∃ (c : G) (m : ℤ), μ₁ * c = c * μ ^ m ∧ l₁ * c = c * l := by
  let V := Rep.ofMulAction k G (G ⧸ Subgroup.zpowers μ)
  let V₁ := Rep.ofMulAction k G (G ⧸ Subgroup.zpowers μ₁)
  have h1 {ν : G} : (ν : G ⧸ Subgroup.zpowers ν) = (1 : G) := by simp [QuotientGroup.eq]
  let v₀ : (fixedPart k h).obj V := ⟨.single ((1 : G) : G ⧸ Subgroup.zpowers μ) 1, by
    change V.ρ μ _ = _
    simp [V, h1]⟩
  obtain ⟨u, hu⟩ := hγ₃ V₁ (.single ((1 : G) : G ⧸ Subgroup.zpowers μ₁) 1) (by simp [V₁, h1])
  obtain ⟨f, hf⟩ := exists_hom (W := V₁) (w := u.1) u.2
  obtain ⟨a, ha⟩ := (bijective_asAlgebraHom (k := k) hμ hμ₀).2 (γ V v₀)
  obtain ⟨b, hb⟩ := (bijective_asAlgebraHom (k := k) hμ₁ hμ₂).2 u.1
  have hf1 : f (.single ((1 : G) : G ⧸ Subgroup.zpowers μ) 1) = u.1 := (hf 1).trans (by simp)
  have hfu : f (γ V v₀) = .single ((1 : G) : G ⧸ Subgroup.zpowers μ₁) 1 := by
    rw [← hγ₁, ← hu]
    exact congrArg _ (Subtype.ext hf1)
  have hfa (v : V) : f (Representation.asAlgebraHom (V.ρ.comp (commutator G).subtype) a v) =
      Representation.asAlgebraHom (V₁.ρ.comp (commutator G).subtype) a (f v) :=
    Rep.to_Module_monoidAlgebra_map_aux V V₁ (V.ρ.comp (commutator G).subtype)
      (V₁.ρ.comp (commutator G).subtype) f.hom.toLinearMap
      (fun c => LinearMap.ext (Rep.hom_comm_apply f (c : G))) a v
  have hab : a * b = 1 := by
    refine (bijective_asAlgebraHom (k := k) hμ₁ hμ₂).1 ?_
    beta_reduce at ha hb ⊢
    rw [map_mul, Module.End.mul_apply, hb, map_one, Module.End.one_apply, ← hfu, ← ha, ← hf1]
    exact (hfa _).symm
  have : UniqueProds (commutator G) :=
    UniqueProds.of_injective_mulHom (commutator G).subtype.toMulHom Subtype.val_injective ‹_›
  obtain ⟨c, r, s, rfl, -, hrs⟩ := MonoidAlgebra.exists_eq_single_of_mul_eq_one hab
  obtain rfl : r = 1 := congrArg Units.val (Subsingleton.elim (Units.mkOfMulEqOne r s hrs) 1)
  have hc : γ V v₀ = .single ((c : G) : G ⧸ Subgroup.zpowers μ) 1 := by
    simpa using ha.symm
  have hinj {x y : G} (hxy : MonoidAlgebra.single (x : G ⧸ Subgroup.zpowers μ) (1 : k) =
      .single (y : G ⧸ Subgroup.zpowers μ) 1) : ∃ m : ℤ, μ ^ m = x⁻¹ * y :=
    QuotientGroup.eq.1 ((MonoidAlgebra.single_left_inj (one_ne_zero (α := k))).1 hxy)
  -- the meridian
  have h2 := hγ₂ V v₀
  rw [hc] at h2
  obtain ⟨m, hm⟩ := hinj (x := c) (y := μ₁ * c) (by simpa [V] using h2.symm)
  refine ⟨c, m, by rw [hm, mul_inv_cancel_left], ?_⟩
  -- the longitude
  obtain ⟨r, hr⟩ := exists_hom (W := V) (μ := μ) (w := V.ρ l v₀.1) (by
    rw [← Module.End.mul_apply, ← map_mul, h.eq, map_mul, Module.End.mul_apply]
    exact congrArg _ v₀.2)
  have h3 : ((fixedPart k h).obj V).ρ (.ofAdd 1) v₀ = (fixedPart k h).map r v₀ := by
    refine Subtype.ext ((coe_fixedRepresentation V.ρ h (.ofAdd 1) v₀).trans ?_)
    rw [toAdd_ofAdd, zpow_one]
    exact (LinearMap.congr_fun (map_one V.ρ) _).symm.trans (hr 1).symm
  have h4 := hγ₄ V v₀
  rw [h3, hγ₁, hc, hr] at h4
  obtain ⟨j, hj⟩ := hinj (x := c * l) (y := l₁ * c) (by simpa [V, v₀] using h4)
  obtain rfl := hμ₀ j (hj ▸ mul_mem (inv_mem (mul_mem c.2 hl)) (mul_mem hl₁ c.2))
  rw [zpow_zero, eq_comm, inv_mul_eq_one] at hj
  exact hj.symm

/-- **Equivalences of the categories of local systems keep the peripheral system**, up to
conjugation and signs: `E` for the representations of the group, with their vector spaces, `F` for
those of `ℤ`, and `α` for the morphisms into the invariants of the meridian. -/
theorem exists_mulEquiv_of_equivalence [Subsingleton kˣ]
    {G' : Type} [Group G'] [UniqueProds G] {l : G} {μ' l' : G'} (h : Commute μ l)
    (h' : Commute μ' l')
    (hμ : Subgroup.zpowers μ ⊔ commutator G = ⊤) (hμ₀ : ∀ n : ℤ, μ ^ n ∈ commutator G → n = 0)
    (hl : l ∈ commutator G) (hμ' : Subgroup.zpowers μ' ⊔ commutator G' = ⊤)
    (hμ₀' : ∀ n : ℤ, μ' ^ n ∈ commutator G' → n = 0) (hl' : l' ∈ commutator G')
    (E : Rep.{0} k G ≌ Rep.{0} k G')
    (ε : E.functor ⋙ forget₂ (Rep.{0} k G') (ModuleCat k) ≅ forget₂ (Rep.{0} k G) (ModuleCat k))
    (F : Rep.{0} k (Multiplicative ℤ) ≌ Rep.{0} k (Multiplicative ℤ))
    (α : ∀ N V, (N ⟶ (fixedPart k h).obj V) ≃
      (F.functor.obj N ⟶ (fixedPart k h').obj (E.functor.obj V)))
    (hα₁ : ∀ {N N'} (f : N' ⟶ N) {V} (g : N ⟶ (fixedPart k h).obj V),
      α N' V (f ≫ g) = F.functor.map f ≫ α N V g)
    (hα₂ : ∀ {N V V'} (g : N ⟶ (fixedPart k h).obj V) (f : V ⟶ V'),
      α N V' (g ≫ (fixedPart k h).map f) = α N V g ≫ (fixedPart k h').map (E.functor.map f)) :
    ∃ (φ : G ≃* G') (c : G') (δ δ' : ℤˣ),
      φ μ = c * μ' ^ (δ : ℤ) * c⁻¹ ∧ φ l = c * l' ^ (δ' : ℤ) * c⁻¹ := by
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_forall_apply E.functor ε
  obtain ⟨κ⟩ := nonempty_forget_iso F.functor
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_forall_apply F.functor κ
  let e (V : Rep.{0} k G) : E.functor.obj V ≃ₗ[k] V := (ε.app V).toLinearEquiv
  let d (N : Rep.{0} k (Multiplicative ℤ)) : F.functor.obj N ≃ₗ[k] N := (κ.app N).toLinearEquiv
  have he {V W : Rep.{0} k G} (f : V ⟶ W) (y) : e W (E.functor.map f y) = f (e V y) :=
    congrArg (fun f => f.hom y) (ε.hom.naturality f)
  have hd {N N' : Rep.{0} k (Multiplicative ℤ)} (f : N ⟶ N') (x : N) :
      (d N').symm (f x) = F.functor.map f ((d N).symm x) :=
    congrArg (fun f => f.hom x) (κ.inv.naturality f)
  let θ (V : Rep.{0} k G) := α _ V (𝟙 _)
  have hθ {V W : Rep.{0} k G} (f : V ⟶ W) : F.functor.map ((fixedPart k h).map f) ≫ θ W =
      θ V ≫ (fixedPart k h').map (E.functor.map f) := by
    rw [← hα₁, ← hα₂, Category.comp_id, Category.id_comp]
  let γ (V : Rep.{0} k G) (v : (fixedPart k h).obj V) : V := e V (θ V ((d _).symm v)).1
  have h1 {V W : Rep.{0} k G} (f : V ⟶ W) (v) : γ W ((fixedPart k h).map f v) = f (γ V v) := by
    have h2 := congrArg (fun f => f ((d _).symm v)) (hθ f)
    refine (congrArg (fun y => e W (θ W y).1) (hd _ v)).trans (Eq.trans ?_ (he f _))
    exact congrArg (fun y : (fixedPart k h').obj _ => e W y.1) h2
  have h2 (V : Rep.{0} k G) (w : V) (hw : V.ρ (φ μ') w = w) : ∃ v, γ V v = w := by
    have hy : (E.functor.obj V).ρ μ' ((e V).symm w) = (e V).symm w := (e V).injective
      ((hφ V μ' _).trans ((congrArg (V.ρ (φ μ')) ((e V).apply_symm_apply w)).trans
        (hw.trans ((e V).apply_symm_apply w).symm)))
    let i := F.functor.objObjPreimageIso ((fixedPart k h').obj (E.functor.obj V))
    obtain ⟨g, hg⟩ := (α _ V).surjective i.hom
    rw [← Category.comp_id g, hα₁] at hg
    refine ⟨d _ (F.functor.map g (i.inv ⟨(e V).symm w, hy⟩)), ?_⟩
    have h3 := congrArg (fun f => f (i.inv ⟨(e V).symm w, hy⟩)) hg
    refine (congrArg (fun y => e V (θ V y).1) ((d _).symm_apply_apply _)).trans ?_
    refine (congrArg (fun y : (fixedPart k h').obj _ => e V y.1)
      (h3.trans (Iso.inv_hom_id_apply i _))).trans ((e V).apply_symm_apply w)
  let n := (ψ.symm (.ofAdd 1)).toAdd
  have h3 (V : Rep.{0} k G) (v) : γ V (((fixedPart k h).obj V).ρ (.ofAdd 1) v) =
      V.ρ (φ l' ^ n) (γ V v) := by
    have h4 : (d _).symm (((fixedPart k h).obj V).ρ (.ofAdd 1) v) =
        (F.functor.obj _).ρ (.ofAdd n) ((d _).symm v) := by
      rw [LinearEquiv.symm_apply_eq]
      refine Eq.trans ?_ (hψ _ _ _).symm
      rw [show ψ (.ofAdd n) = .ofAdd 1 from ψ.apply_symm_apply _]
      exact congrArg _ ((d _).apply_symm_apply v).symm
    refine (congrArg (fun y => e V (θ V y).1) h4).trans ?_
    refine (congrArg (fun y : (fixedPart k h').obj _ => e V y.1)
      (Rep.hom_comm_apply (θ V) _ _)).trans ?_
    rw [← map_zpow]
    exact hφ V (l' ^ n) _
  have hG : (commutator G').map φ.toMonoidHom = commutator G := by
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ φ.surjective,
      commutator_def]
  have hG' (x : G') : φ x ∈ commutator G ↔ x ∈ commutator G' := by
    rw [← hG]
    exact Subgroup.mem_map_iff_mem (f := φ.toMonoidHom) φ.injective
  have hμ₁ : Subgroup.zpowers (φ μ') ⊔ commutator G = ⊤ := by
    have h1 := congrArg (Subgroup.map φ.toMonoidHom) hμ'
    rwa [Subgroup.map_sup, hG, MonoidHom.map_zpowers,
      Subgroup.map_top_of_surjective _ φ.surjective] at h1
  obtain ⟨c, m, hc, hc'⟩ := exists_conj (μ₁ := φ μ') (l₁ := φ l' ^ n) h hμ hμ₀ hl hμ₁
    (fun n hn => hμ₀' n ((hG' _).1 (by rwa [map_zpow]))) (zpow_mem ((hG' _).2 hl') n)
    γ h1 (fun V v => (hφ V _ _).symm.trans (congrArg _ (θ V _).2)) h2 h3
  have hn : IsUnit n := by
    refine IsUnit.of_mul_eq_one (ψ (.ofAdd 1)).toAdd ?_
    have h4 : ψ (.ofAdd 1) ^ n = .ofAdd 1 := by
      rw [← map_zpow, ← ofAdd_zsmul, zsmul_one]
      exact ψ.apply_symm_apply _
    have h5 := congrArg Multiplicative.toAdd h4
    simpa using h5
  have hm : IsUnit m := by
    obtain ⟨_, ⟨j, rfl⟩, y, hy, h4⟩ := Subgroup.mem_sup_of_normal_right.1
      (show μ ∈ Subgroup.zpowers (φ μ') ⊔ commutator G by rw [hμ₁]; trivial)
    refine IsUnit.of_mul_eq_one j (sub_eq_zero.1 (hμ₀ _ ?_))
    have h5 := congrArg Abelianization.of hc
    have h6 := congrArg Abelianization.of h4
    have h7 : Abelianization.of y = 1 := (QuotientGroup.eq_one_iff y).2 hy
    rw [map_mul, map_mul, mul_comm, mul_right_inj, map_zpow] at h5
    rw [map_mul, h7, mul_one, map_zpow, h5, ← zpow_mul] at h6
    refine (QuotientGroup.eq_one_iff _).1 (?_ : Abelianization.of _ = 1)
    rw [map_zpow, zpow_sub_one, h6, mul_inv_cancel]
  refine ⟨φ.symm, φ.symm c⁻¹, hm.unit, hn.unit, φ.injective ?_, φ.injective ?_⟩
  · simp only [map_mul, map_inv, map_zpow, MulEquiv.apply_symm_apply, inv_inv, IsUnit.unit_spec]
    rw [eq_mul_inv_of_mul_eq hc, conj_zpow, ← zpow_mul, Int.isUnit_mul_self hm]
    group
  · simp only [map_mul, map_inv, map_zpow, MulEquiv.apply_symm_apply, inv_inv, IsUnit.unit_spec]
    rw [mul_assoc, hc', inv_mul_cancel_left]

end Knot.ConormalSheaf
