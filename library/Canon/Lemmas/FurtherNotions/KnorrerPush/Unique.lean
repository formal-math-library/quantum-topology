import Canon.Lemmas.FurtherNotions.KnorrerPush.Filtration
import Canon.Lemmas.FurtherNotions.KnorrerPush.Perturbation
import Canon.Lemmas.FurtherNotions.KnorrerPush.Projection

/-!
# Every Koszul extension is universal

A factorization on the zeros of coordinates has an extension whose values are the product with an
exterior algebra and whose differential starts with the Koszul differential of the coordinates.  The
projection of every such extension to the part without generators is universal among the maps from
restrictions.  So the extension is unique up to isomorphism.

## Main definitions

* `FurtherNotions.KnorrerPush.IsKoszulExtension`: such an extension.

## Main results

* `FurtherNotions.KnorrerPush.IsKoszulExtension.isUniversalProjection`: the universal property.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open FurtherTheory FurtherNotions.OblomkovRozansky
open FurtherTheory.EquivariantSplitting hiding valueC
open EquivariantFactorization (IsConstantMap)

namespace FurtherNotions.KnorrerPush

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  (V : SubMulAction (EquivGroup G n ℓ) S.Point) [Fact (S.IsClosedLocus V)]

/-! ### Restriction of cochains -/

section Restriction

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- The restriction of cochains to a subspace. -/
def restrictC : S.cochains W →ₗ[ℂ] (S.restrictSpace V).cochains W where
  toFun m := ⟨fun T z => m.1 T z.1, fun T =>
    comp_mem_regularMaps (S.inclusion V).toFun (S.inclusion V).regular (m.2 T)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coe_restrictC (m : S.cochains W) :
    (restrictC V m).1 = (S.inclusion V).comap m.1 :=
  funext fun T => funext fun z => (comap_apply (S.inclusion V) m.1 T z).symm

theorem restrictC_extC (a : Root n ℓ) (m : S.cochains W) :
    restrictC V (extC a m) = extC a (restrictC V m) :=
  Subtype.ext (funext fun T => funext fun z => by
    show Forms.ext a m.1 T z.1 = _
    rw [coe_extC, ext_coeff, ext_coeff]
    rfl)

theorem restrictC_mulC (g : S.ring) (m : S.cochains W) :
    restrictC V (mulC g m) =
      mulC (S := S.restrictSpace V) ⟨_, (S.inclusion V).regular g.1 g.2⟩ (restrictC V m) :=
  rfl

theorem restrictC_constC (w : W) : restrictC V (constC w) = constC w :=
  Subtype.ext (funext fun T => funext fun z => by
    show Forms.single ∅ (fun _ => w) T z.1 = Forms.single ∅ (fun _ => w) T z
    by_cases hT : T = ∅ <;> simp [Forms.single, hT])

end Restriction

variable {F : S.Point → ℂ} {N N' : MixedFactorization S F}

/-- The restriction of cochains, with values in the restricted factorization. -/
def restrictObjC (N : MixedFactorization S F) :
    S.cochains N.carrier →ₗ[ℂ]
      (S.restrictSpace V).cochains ((S.inclusion V).pullbackObj N).carrier :=
  restrictC V

theorem restrictObjC_signC (m : S.cochains N.carrier) :
    restrictObjC V N (signC N.sign m) =
      signC ((S.inclusion V).pullbackObj N).sign (restrictObjC V N m) :=
  rfl

theorem restrictObjC_weightC (s : StrongGroup G n ℓ) (m : S.cochains N.carrier) :
    restrictObjC V N (weightC N.rep s m) =
      weightC ((S.inclusion V).pullbackObj N).rep s (restrictObjC V N m) :=
  Subtype.ext (funext fun T => funext fun z => by
    rw [coe_weightC]
    show (weightC N.rep s m).1 T z.1 = _
    rw [coe_weightC]
    exact congrArg (fun g => (∏ a ∈ T, (rootWeight G a s : ℂ)) • N.rep g (m.1 T _))
      (restrictHom_copies (S.inclusion V) _).symm)

theorem restrictObjC_cochainTotal (m : S.cochains N.carrier) :
    cochainTotal ((S.inclusion V).pullbackObj N) (restrictObjC V N m) =
      restrictObjC V N (cochainTotal N m) :=
  Subtype.ext ((congrArg ((S.inclusion V).pullbackObj N).total (coe_restrictC V m)).trans
    (((S.inclusion V).comap_totalOp N.rational N.sign N.diff m.2).trans
      (coe_restrictC V (cochainTotal N m)).symm))

theorem restrictObjC_cochainMap (f : N ⟶ N') (m : S.cochains N.carrier) :
    cochainMap ((S.inclusion V).pullbackMap f) (restrictObjC V N m) =
      restrictObjC V N' (cochainMap f m) :=
  Subtype.ext ((congrArg ((S.restrictSpace V).act N.sign N'.sign ((S.inclusion V).comap f.field))
    (coe_restrictC V m)).trans (((S.inclusion V).act_comap N.sign N'.sign f.field m.1).trans
      (coe_restrictC V (cochainMap f m)).symm))

/-- Maps from restrictions agree once they do so on the restrictions of cochains. -/
theorem hom_ext_restrictObjC
    {X : MixedFactorization (S.restrictSpace V) fun z => F ((S.inclusion V).toFun z)}
    {f g : (S.inclusion V).pullbackObj N ⟶ X}
    (h : ∀ m, cochainMap f (restrictObjC V N m) = cochainMap g (restrictObjC V N m)) : f = g :=
  EquivariantFactorization.Hom.ext (field_ext_of_const fun v => by
    have h₁ := congrArg Subtype.val (h (constC v))
    have h₂ : restrictObjC V N (constC v) = constC v := restrictC_constC V v
    rwa [h₂] at h₁)

/-! ### Extension of operators -/

section Extension

variable {V} {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {r : S.Point → S.Point} (hr : ∀ z, r z ∈ V) (hr' : ∀ a ∈ S.ring, (fun z => a (r z)) ∈ S.ring)

/-- The extension of cochains from a subspace along a retraction. -/
def extendC : (S.restrictSpace V).cochains W →ₗ[ℂ] S.cochains W where
  toFun m := ⟨fun T z => m.1 T ⟨r z, hr z⟩, fun T =>
    comp_mem_regularMaps (fun z => (⟨r z, hr z⟩ : (S.restrictSpace V).Point)) (by
      rintro _ ⟨a, ha, rfl⟩
      exact hr' a ha) (m.2 T)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem extendC_weightC (hrs : ∀ s z, r (strongIncl G n ℓ s • z) = strongIncl G n ℓ s • r z)
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (s : StrongGroup G n ℓ)
    (m : (S.restrictSpace V).cochains W) :
    extendC hr hr' (weightC ρ s m) = weightC ρ s (extendC hr hr' m) :=
  Subtype.ext (funext fun T => funext fun z => by
    have e : (strongIncl G n ℓ s)⁻¹ • (⟨r z, hr z⟩ : (S.restrictSpace V).Point) =
        ⟨r ((strongIncl G n ℓ s)⁻¹ • z), hr _⟩ := Subtype.ext (by
      show _ • r z = r _
      rw [← map_inv]
      exact (hrs s⁻¹ z).symm)
    rw [coe_weightC]
    show (weightC ρ s m).1 T ⟨r z, hr z⟩ = _
    rw [coe_weightC, e]
    rfl)

include hr hr' in
/-- Operators to the cochains on a subspace extend, if the space retracts to it. -/
theorem exists_extension (hrs : ∀ s z, r (strongIncl G n ℓ s • z) = strongIncl G n ℓ s • r z)
    (hrv : ∀ z ∈ V, r z = z) {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
    {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : W' →ₗ[ℂ] W'} (h' : IsParityRep R₀ ρ' σ')
    {j : W →ₗ[ℂ] W'} (hjσ : ∀ w, σ' (j w) = j (σ w))
    (hjρ : ∀ s w, ρ' (strongIncl G n ℓ s) (j w) = j (ρ (strongIncl G n ℓ s) w)) {p : ℤ}
    {A : (S.restrictSpace V).cochains ((S.inclusion V).pullbackObj N).carrier →ₗ[ℂ]
      (S.restrictSpace V).cochains W}
    (hA : IsFormMap ⊤ p ((S.inclusion V).pullbackObj N).rep ((S.inclusion V).pullbackObj N).sign
      ρ σ A) :
    ∃ B : S.cochains N.carrier →ₗ[ℂ] S.cochains W', IsFormMap ⊤ p N.rep N.sign ρ' σ' B ∧
      ∀ m, restrictC V (B m) = valueC j (A (restrictObjC V N m)) := by
  let B₀ : N.carrier →ₗ[ℂ] S.cochains W' :=
    valueC j ∘ₗ extendC hr hr' ∘ₗ A ∘ₗ restrictObjC V N ∘ₗ constC
  have h₁ (w : N.carrier) : B₀ (N.sign w) = (-1 : ℂ) ^ p • signC σ' (B₀ w) := by
    simp only [B₀, LinearMap.comp_apply]
    rw [← signC_constC, restrictObjC_signC, hA.map_sign, map_smul, map_smul]
    exact congrArg _ (Subtype.ext (funext fun T => funext fun z => by
      simp [extendC, Forms.totalSign, hjσ]))
  have h₂ (s) (w : N.carrier) : B₀ (N.rep (strongIncl G n ℓ s) w) =
      (s.2.2.2 : ℂ) ^ p • weightC ρ' s (B₀ w) := by
    simp only [B₀, LinearMap.comp_apply]
    rw [← weightC_constC, restrictObjC_weightC, hA.map_weight s trivial, map_smul, map_smul,
      extendC_weightC hr hr' hrs]
    exact congrArg _ (Subtype.ext (funext fun T => funext fun z => by simp [hjρ]))
  obtain ⟨B, hB, e⟩ := exists_isFormMap (isParityRep_rep N) h' h₁ h₂
  refine ⟨B, hB, fun m => ?_⟩
  induction m using EquivariantSplitting.cochains_induction with
  | const w =>
    rw [e]
    refine Subtype.ext (funext fun T => funext fun z => ?_)
    show j ((A (restrictObjC V N (constC w))).1 T ⟨r z.1, hr _⟩) = j _
    exact congrArg (fun z => j ((A (restrictObjC V N (constC w))).1 T z)) (Subtype.ext (hrv _ z.2))
  | add m m' hm hm' => rw [map_add, map_add, hm, hm', map_add, map_add, map_add]
  | mul g m hm =>
    have h₃ : restrictObjC V N (mulC g m) =
        mulC (S := S.restrictSpace V) ⟨_, (S.inclusion V).regular g.1 g.2⟩ (restrictObjC V N m) :=
      rfl
    rw [hB.map_mul, restrictC_mulC, hm, h₃, hA.map_mul, valueC_mulC]
  | ext a m hm =>
    have h₃ : restrictObjC V N (extC a m) = extC a (restrictObjC V N m) := restrictC_extC V a m
    rw [hB.map_ext, map_smul, restrictC_extC, hm, h₃, hA.map_ext, map_smul]
    refine congrArg _ (Subtype.ext (funext fun T => funext fun z => ?_))
    rw [coe_extC, coe_valueC, coe_extC, ext_coeff, ext_coeff]
    split_ifs <;> simp

end Extension

/-! ### The universal property -/

section Universal

variable {V} {ι : Type*} [Fintype ι] {P : MixedFactorization S F}
  {M : MixedFactorization (S.restrictSpace V) fun z => F ((S.inclusion V).toFun z)}

/-- An extension `P` of a factorization `M` from the zeros of coordinates `c`, with weights `χ`.
The operators `e` and `i` act as the generators of an exterior algebra and as the contractions with
the dual ones, and `M` is the part without generators, with the projection `q` and the inclusion
`j`.  The differential is the Koszul differential of the coordinates, up to terms that do not lower
the number of generators. -/
structure IsKoszulExtension (c : ι → S.Point → ℂ) (χ : ι → StrongGroup G n ℓ → ℂˣ)
    (e i : ι → Module.End ℂ P.carrier) (q : P.carrier →ₗ[ℂ] M.carrier)
    (j : M.carrier →ₗ[ℂ] P.carrier) : Prop extends IsKoszulAction e i where
  isConstant : IsConstantMap ((S.inclusion V).pullbackObj P) M q
  diff_sub_mem : ∀ z k, ∀ v ∈ generatorPart e k,
    P.diff ∅ z v - ∑ a, c a z • i a v ∈ generatorPart e k
  sign_ext : ∀ a v, P.sign (e a v) = -e a (P.sign v)
  sign_int : ∀ a v, P.sign (i a v) = -i a (P.sign v)
  ext_rep : ∀ a s v, (s.2.2.2 : ℂ) • e a (P.rep (strongIncl G n ℓ s) v) =
    (χ a s : ℂ) • P.rep (strongIncl G n ℓ s) (e a v)
  int_ext_rep : ∀ a s v, i a (e a (P.rep (strongIncl G n ℓ s) v)) =
    P.rep (strongIncl G n ℓ s) (i a (e a v))
  project_ext : ∀ a v, q (e a v) = 0
  eq_zero : ∀ v, (∀ a, i a v = 0) → q v = 0 → v = 0
  project_incl : ∀ w, q (j w) = w
  sign_incl : ∀ w, P.sign (j w) = j (M.sign w)
  rep_incl : ∀ s w, P.rep (strongIncl G n ℓ s) (j w) = j (M.rep (strongIncl G n ℓ s) w)

namespace IsKoszulExtension

variable {c : ι → S.Point → ℂ} {χ : ι → StrongGroup G n ℓ → ℂˣ} {e i : ι → Module.End ℂ P.carrier}
  {q : P.carrier →ₗ[ℂ] M.carrier} {j : M.carrier →ₗ[ℂ] P.carrier}
  (hP : IsKoszulExtension (V := V) c χ e i q j)

/-- The part without generators of a cochain, at the zeros of the coordinates. -/
def projectC (_ : IsKoszulExtension (V := V) c χ e i q j) :
    S.cochains P.carrier →ₗ[ℂ] (S.restrictSpace V).cochains M.carrier :=
  valueC q ∘ₗ restrictC V

theorem cochainMap_hom (m : S.cochains P.carrier) :
    cochainMap hP.isConstant.hom (restrictObjC V P m) = hP.projectC m :=
  Subtype.ext (hP.isConstant.act_eq _)

theorem projectC_cochainTotal (m : S.cochains P.carrier) :
    hP.projectC (cochainTotal P m) = cochainTotal M (hP.projectC m) := by
  rw [← hP.cochainMap_hom, ← restrictObjC_cochainTotal, cochainMap_cochainTotal,
    hP.cochainMap_hom]

theorem mem_ker_projectC {m : S.cochains P.carrier} :
    m ∈ LinearMap.ker hP.projectC ↔ ∀ T, ∀ z ∈ V, q (m.1 T z) = 0 :=
  ⟨fun h T z hz => congrFun (congrFun (congrArg Subtype.val h) T) ⟨z, hz⟩,
    fun h => Subtype.ext (funext fun T => funext fun z => h T z.1 z.2)⟩

variable {τ : ι → S.Point → ℂ → S.Point} (h : ∀ a, IsWeightedTranslation S (c a) (τ a) (χ a))
  (hc : ∀ a b, a ≠ b → ∀ z t, c a (τ b z t) = c a z) (hV : ∀ z, z ∈ V ↔ ∀ a, c a z = 0)
  (hF : F ∈ S.ring)
include h hc hV

/-- Maps from restrictions to the part without generators extend. -/
theorem exists_projectC_eq {p : ℤ}
    {A : (S.restrictSpace V).cochains ((S.inclusion V).pullbackObj N).carrier →ₗ[ℂ]
      (S.restrictSpace V).cochains M.carrier}
    (hA : IsFormMap ⊤ p ((S.inclusion V).pullbackObj N).rep ((S.inclusion V).pullbackObj N).sign
      M.rep M.sign A) :
    ∃ B : S.cochains N.carrier →ₗ[ℂ] S.cochains P.carrier,
      IsFormMap ⊤ p N.rep N.sign P.rep P.sign B ∧
        ∀ m, hP.projectC (B m) = A (restrictObjC V N m) := by
  have hr (z) : dropPoint c τ Finset.univ.toList z ∈ V :=
    (hV _).2 fun a => coordinate_dropPoint h hc (by simp) z
  have hrv (z) (hz : z ∈ V) : dropPoint c τ Finset.univ.toList z = z := by
    induction (Finset.univ : Finset ι).toList with
    | nil => rfl
    | cons a l ih =>
      show τ a (dropPoint c τ l z) (-c a (dropPoint c τ l z)) = z
      rw [ih, (hV z).1 hz, neg_zero, (h a).isTranslation.zero]
  obtain ⟨B, hB, e⟩ := exists_extension hr (fun a ha => comp_dropPoint_mem h _ ha)
    (dropPoint_smul h _) hrv (isParityRep_rep P) hP.sign_incl hP.rep_incl hA
  exact ⟨B, hB, fun m => (congrArg (valueC q) (e m)).trans
    (Subtype.ext (funext fun T => funext fun z => hP.project_incl _))⟩

include hF

/-- Maps with values in the cochains whose part without generators vanishes at the zeros of the
coordinates are commutators. -/
theorem exists_commutator {p : ℤ} {A : S.cochains N.carrier →ₗ[ℂ] S.cochains P.carrier}
    (hA : IsFormMap ⊤ p N.rep N.sign P.rep P.sign A) (hAq : ∀ m, hP.projectC (A m) = 0)
    (hA' : ∀ m, cochainTotal P (A m) = (-1 : ℂ) ^ p • A (cochainTotal N m)) :
    ∃ B : S.cochains N.carrier →ₗ[ℂ] S.cochains P.carrier,
      IsFormMap ⊤ (p - 1) N.rep N.sign P.rep P.sign B ∧ (∀ m, hP.projectC (B m) = 0) ∧
        ∀ m, A m = cochainTotal P (B m) + (-1 : ℂ) ^ p • B (cochainTotal N m) := by
  have he := hP.toIsKoszulAction
  have hker (a v) (hv : q v = 0) : q (i a (e a v)) = 0 := by
    have h₁ : i a (e a v) + e a (i a v) = v := LinearMap.congr_fun (he.int_ext_self a) v
    have h₂ := congrArg q h₁
    rwa [map_add, hP.project_ext, add_zero, hv] at h₂
  refine KnorrerPush.exists_commutator (s := contractC h e i Finset.univ.toList)
    (K := LinearMap.ker hP.projectC) (Φ := generatorFiltration S e) hF
    (fun m => contractC_signC h m hP.sign_ext hP.sign_int)
    (fun g m => contractC_weightC h m (fun a => hP.ext_rep a g) fun a => hP.int_ext_rep a g)
    (fun a m hm => ?_) (fun g m hm => ?_) (fun m hm => ?_) (fun m => ?_) generatorFiltration_zero
    generatorFiltration_eq_bot (fun k a m => extC_mem_generatorFiltration a)
    (fun k g m => mulC_mem_generatorFiltration g)
    (fun k m => contractC_mem_generatorFiltration h he _) (fun k m hm hk => ?_) hA hAq hA'
  · refine hP.mem_ker_projectC.2 fun T z hz => ?_
    rw [coe_extC, ext_coeff]
    split_ifs
    · rw [map_smul, hP.mem_ker_projectC.1 hm _ z hz, smul_zero]
    · exact map_zero q
  · exact hP.mem_ker_projectC.2 fun T z hz => by
      rw [coe_mulC, map_smul, hP.mem_ker_projectC.1 hm T z hz, smul_zero]
  · exact (hP.projectC_cochainTotal m).trans ((congrArg _ hm).trans (map_zero _))
  · exact hP.mem_ker_projectC.2 fun T z _ => contractC_mem h m (V := ⊤) (V' := LinearMap.ker q)
      (fun a v _ => hP.project_ext a v) hker (fun _ => trivial) z
  · have h₁ := koszulC_contractC h he m hc Finset.univ.nodup_toList
    rw [clearC_eq_zero h he m hc hP.project_ext (fun v hv => hP.eq_zero v fun a => hv a (by simp))
      fun T z hz => hP.mem_ker_projectC.1 hm T z ((hV z).2 fun a => hz a (by simp)), sub_zero] at h₁
    have h₂ := cochainTotal_sub_mem h hP.diff_sub_mem (contractC_mem_generatorFiltration h he
      Finset.univ.toList hk)
    have h₃ := contractC_mem_generatorFiltration h he Finset.univ.toList
      (cochainTotal_sub_mem h hP.diff_sub_mem hk)
    convert neg_mem (add_mem h₂ h₃) using 1
    rw [map_sub]
    nth_rewrite 1 [← h₁]
    abel

/-- A map on the zeros of the coordinates comes from a map to the extension. -/
theorem exists_comp_hom (g : (S.inclusion V).pullbackObj N ⟶ M) :
    ∃ f : N ⟶ P, (S.inclusion V).pullbackMap f ≫ hP.isConstant.hom = g := by
  obtain ⟨B, hB, e₁⟩ := hP.exists_projectC_eq h hc hV (isFormMap_cochainMap g)
  have hF₁ (m) : cochainTotal P (cochainTotal P m) = mulC ⟨F, hF⟩ m :=
    Subtype.ext (cochainTotal_cochainTotal P m)
  have hF₂ (m) : cochainTotal N (cochainTotal N m) = mulC ⟨F, hF⟩ m :=
    Subtype.ext (cochainTotal_cochainTotal N m)
  have hA := hB.commutator (isParityRep_rep N) (isParityRep_rep P)
    (isHomogeneousFor_top N.homogeneous) (isHomogeneousFor_top P.homogeneous)
  rw [zpow_zero, one_smul] at hA
  obtain ⟨B', hB', e₂, e₃⟩ := hP.exists_commutator h hc hV hF hA (fun m => by
      show hP.projectC (cochainTotal P (B m) - B (cochainTotal N m)) = 0
      rw [map_sub, hP.projectC_cochainTotal, e₁, e₁, ← restrictObjC_cochainTotal,
        cochainMap_cochainTotal, sub_self]) fun m => by
      show cochainTotal P (cochainTotal P (B m) - B (cochainTotal N m)) =
        (-1 : ℂ) ^ (1 : ℤ) • (cochainTotal P (B (cochainTotal N m)) -
          B (cochainTotal N (cochainTotal N m)))
      rw [map_sub, hF₁, hF₂, hB.map_mul, zpow_one]
      module
  refine ⟨homOfCochainMap (B + (-1 : ℂ) • B') (hB.add (hB'.smul _)) fun m => ?_,
    hom_ext_restrictObjC V fun m => ?_⟩
  · have h₁ : cochainTotal P (B m) - B (cochainTotal N m) = _ := e₃ m
    show B _ + (-1 : ℂ) • B' _ = cochainTotal P (B m + (-1 : ℂ) • B' m)
    rw [zero_add, zpow_one] at h₁
    rw [map_add, map_smul, sub_eq_iff_eq_add.1 h₁]
    module
  · rw [cochainMap_comp, restrictObjC_cochainMap, hP.cochainMap_hom, cochainMap_homOfCochainMap,
      ← e₁]
    show hP.projectC (B m + (-1 : ℂ) • B' m) = _
    rw [map_add, map_smul, e₂, smul_zero, add_zero]

/-- Maps to the extension are homotopic once they are so on the zeros of the coordinates. -/
theorem homotopic_of_comp_hom {f f' : N ⟶ P} (hf : EquivariantFactorization.homotopic
    ((S.inclusion V).pullbackMap f ≫ hP.isConstant.hom)
    ((S.inclusion V).pullbackMap f' ≫ hP.isConstant.hom)) :
    EquivariantFactorization.homotopic f f' := by
  obtain ⟨k, hk, ek⟩ := (homotopic_iff _ _).1 hf
  obtain ⟨B, hB, e₁⟩ := hP.exists_projectC_eq h hc hV hk
  have hF₁ (m) : cochainTotal P (cochainTotal P m) = mulC ⟨F, hF⟩ m :=
    Subtype.ext (cochainTotal_cochainTotal P m)
  have hF₂ (m) : cochainTotal N (cochainTotal N m) = mulC ⟨F, hF⟩ m :=
    Subtype.ext (cochainTotal_cochainTotal N m)
  have hB' := hB.commutator (isParityRep_rep N) (isParityRep_rep P)
    (isHomogeneousFor_top N.homogeneous) (isHomogeneousFor_top P.homogeneous)
  have hA := ((isFormMap_cochainMap f).add ((isFormMap_cochainMap f').smul (-1))).add
    (hB'.smul (-1))
  have eA (m) : (cochainMap f + (-1 : ℂ) • cochainMap f' + (-1 : ℂ) • (cochainTotal P ∘ₗ B -
      (-1 : ℂ) ^ (-1 : ℤ) • B ∘ₗ cochainTotal N)) m =
        cochainMap f m - cochainMap f' m - (cochainTotal P (B m) + B (cochainTotal N m)) := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      zpow_neg_one, inv_neg_one]
    module
  obtain ⟨B', hB', -, e₂⟩ := hP.exists_commutator h hc hV hF hA (fun m => by
      refine (congrArg hP.projectC (eA m)).trans ?_
      have h₁ := ek (restrictObjC V N m)
      rw [cochainMap_comp, cochainMap_comp, restrictObjC_cochainMap, restrictObjC_cochainMap,
        hP.cochainMap_hom, hP.cochainMap_hom, restrictObjC_cochainTotal, ← e₁, ← e₁,
        ← hP.projectC_cochainTotal] at h₁
      rw [map_sub, map_sub, map_add, h₁, sub_self]) fun m => by
      refine (congrArg (cochainTotal P) (eA m)).trans (Eq.trans ?_ (congrArg _ (eA _).symm))
      rw [map_sub, map_sub, map_add, hF₁, hF₂, hB.map_mul, cochainMap_cochainTotal,
        cochainMap_cochainTotal, zpow_zero, one_smul]
      abel
  refine (homotopic_iff _ _).2 ⟨B + B', hB.add hB', fun m => ?_⟩
  have h₁ := (eA m).symm.trans (e₂ m)
  rw [zpow_zero, one_smul, sub_eq_iff_eq_add] at h₁
  rw [h₁, LinearMap.add_apply, LinearMap.add_apply, map_add]
  abel

include hP in
/-- Every Koszul extension is universal: the maps to it are the maps from restrictions to its part
without generators. -/
theorem isUniversalProjection : IsUniversalProjection (S.inclusion V) P M q := by
  refine ⟨hP.isConstant, fun N => ⟨fun f f' hf => ?_, fun g => ?_⟩⟩
  · obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
    obtain ⟨f', rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f'
    exact CategoryTheory.Quotient.sound _ (hP.homotopic_of_comp_hom h hc hV hF
      ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 hf))
  · obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g
    obtain ⟨f, rfl⟩ := hP.exists_comp_hom h hc hV hF g
    exact ⟨(CategoryTheory.Quotient.functor _).map f, rfl⟩

end IsKoszulExtension

end Universal

end FurtherNotions.KnorrerPush

end
