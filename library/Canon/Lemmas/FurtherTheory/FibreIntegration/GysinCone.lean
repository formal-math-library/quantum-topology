/-
The Gysin sequence of a global angular cochain, as the exactness of a cone.
-/
import Canon.Lemmas.FurtherTheory.FibreIntegration.SphereAtlas
import Canon.Lemmas.RelativeCohomology.TriadCup

/-!
# The cone of a global angular cochain

For a map `p : E → B` and a cochain `ψ` of degree two of `E` with `δψ = p^* ε`, `ε` a cocycle of
`B`, the map `c ↦ (c ⌣ ε, ± p^* c ⌣ ψ)` goes from the cochains of `B`, lowered by two degrees, to
the mapping cone of `p^*`.  Over a sphere atlas, `ψ` angular, its cone is exact: this is the Gysin
sequence, proved on each chart from the cohomology of a product with a sphere and glued.

## Main definitions

* `FurtherTheory.pullHom p`: pull-back, as a map of cochain systems.
* `FurtherTheory.gysinHom hψ hε`: the map of an angular cochain.

## Main results

* `FurtherTheory.SphereAtlas.IsAngular.isExactAt_gysinHom`: exactness.
-/

open AlgebraicTopology Set OpenCochains

noncomputable section

namespace FurtherTheory

variable {B E S : Type} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace S]

/-- A cochain as a member of the system of a space. -/
abbrev toBase {n : ℕ} (φ : singularCochain B ℤ n) : relativeCochains ℤ B ℤ (∅ : Set B) n :=
  ⟨φ, mem_relativeCochains_empty φ⟩

/-- A cochain extended by zero restricts to itself. -/
theorem restrict_extendByZero {T : Set B} {k : ℕ} (χ : singularCochain ↥T ℤ k) :
    singularCochainMap ℤ ℤ k (subsetInclusion T) (extendByZero T χ) = χ :=
  funext fun τ => extendByZero_singularSimplexMap χ τ

/-- Cup products of cochains commute with integral multiples. -/
theorem cochainCup_zsmul_zsmul {X : Type} [TopologicalSpace X] (m q : ℕ) (k l : ℤ)
    (φ : singularCochain X ℤ m) (χ : singularCochain X ℤ q) :
    cochainCup (LinearMap.mul ℤ ℤ) m q (k • φ) (l • χ) =
      (k * l) • cochainCup (LinearMap.mul ℤ ℤ) m q φ χ := by
  funext σ
  rw [Pi.smul_apply, cochainCup_apply, cochainCup_apply, Pi.smul_apply, Pi.smul_apply]
  simp only [LinearMap.mul_apply', smul_eq_mul]
  ring

/-- Cup products of cochains commute with integral multiples in the first factor. -/
theorem cochainCup_zsmul_left {X : Type} [TopologicalSpace X] (m q : ℕ) (k : ℤ)
    (φ : singularCochain X ℤ m) (χ : singularCochain X ℤ q) :
    cochainCup (LinearMap.mul ℤ ℤ) m q (k • φ) χ =
      k • cochainCup (LinearMap.mul ℤ ℤ) m q φ χ := by
  simpa using cochainCup_zsmul_zsmul m q k 1 φ χ

/-- The Leibniz rule in the degrees used here. -/
theorem coboundary_cup {X : Type} [TopologicalSpace X] (m q : ℕ) (φ : singularCochain X ℤ m)
    (χ : singularCochain X ℤ q) :
    singularCoboundary ℤ X ℤ (m + q) (cochainCup (LinearMap.mul ℤ ℤ) m q φ χ) =
      cochainCupAux (LinearMap.mul ℤ ℤ) (m + 1) q (m + q + 1)
          (singularCoboundary ℤ X ℤ m φ) χ +
        (-1 : ℤ) ^ m • cochainCup (LinearMap.mul ℤ ℤ) m (q + 1) φ
          (singularCoboundary ℤ X ℤ q χ) := by
  rw [cochainCup_eq_cochainCupAux, singularCoboundary_cochainCupAux, cochainCup_eq_cochainCupAux]
  rfl

/-- The pull-back of cochains as a map to the cochains of the total space moved up one degree. -/
def pullHom (p : C(E, B)) :
    CochainSystem.Hom (base ℤ B) (pair ℤ p (∅ : Set E)).shift where
  app n := ((singularCochainMap ℤ ℤ n p).comp
    (relativeCochains ℤ B ℤ (∅ : Set B) n).subtype).codRestrict _
      fun _ => mem_relativeCochains_empty _
  d_app n x := Subtype.ext (singularCochainMap_singularCoboundary ℤ ℤ n p x.1).symm
  app_mem _ _ _ hx := mem_pairVanish_iff.2 ((mem_pairVanish_iff.1 hx).singularCochainMap ℤ p)

/-- The mapping cone of the pull-back. -/
abbrev pullCone (p : C(E, B)) : CochainSystem.{0, 0} ℤ B :=
  CochainSystem.cone (pullHom p)

/-- The two parts `c ↦ (c ⌣ ε, (-1)^m p^* c ⌣ ψ)` of the Gysin map in degree `m`. -/
def gysinApp (p : C(E, B)) (ψ : singularCochain E ℤ 2) (ε : singularCochain B ℤ 3) (m : ℕ) :
    relativeCochains ℤ B ℤ (∅ : Set B) m →ₗ[ℤ]
      relativeCochains ℤ B ℤ (∅ : Set B) (m + 3) × relativeCochains ℤ E ℤ (∅ : Set E) (m + 2) :=
  ((((cochainCup (LinearMap.mul ℤ ℤ) m 3).flip ε).comp
      (relativeCochains ℤ B ℤ (∅ : Set B) m).subtype).codRestrict _
        fun _ => mem_relativeCochains_empty _).prod
    ((((cochainCup (LinearMap.mul ℤ ℤ) m 2).flip ((-1 : ℤ) ^ m • ψ)).comp
      ((singularCochainMap ℤ ℤ m p).comp
        (relativeCochains ℤ B ℤ (∅ : Set B) m).subtype)).codRestrict _
          fun _ => mem_relativeCochains_empty _)

/-- The map `c ↦ (c ⌣ ε, ± p^* c ⌣ ψ)` of cochain systems. -/
def gysinHom {p : C(E, B)} {ψ : singularCochain E ℤ 2} {ε : singularCochain B ℤ 3}
    (hψ : singularCoboundary ℤ E ℤ 2 ψ = singularCochainMap ℤ ℤ 3 p ε)
    (hε : singularCoboundary ℤ B ℤ 3 ε = 0) :
    CochainSystem.Hom (base ℤ B).shift.shift (pullCone p) where
  app n := match n with
    | 0 => 0
    | 1 => 0
    | m + 2 => gysinApp p ψ ε m
  d_app n x := by
    match n with
    | 0 => exact map_zero _
    | 1 => exact (map_zero _).trans (map_zero (gysinApp p ψ ε 0)).symm
    | m + 2 =>
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change singularCoboundary ℤ B ℤ (m + 3) (cochainCup (LinearMap.mul ℤ ℤ) m 3 x.1 ε) =
          cochainCup (LinearMap.mul ℤ ℤ) (m + 1) 3 (singularCoboundary ℤ B ℤ m x.1) ε
        rw [coboundary_cup, hε, map_zero, smul_zero, add_zero]
        rfl
      · change singularCochainMap ℤ ℤ (m + 3) p (cochainCup (LinearMap.mul ℤ ℤ) m 3 x.1 ε) -
            singularCoboundary ℤ E ℤ (m + 2) (cochainCup (LinearMap.mul ℤ ℤ) m 2
              (singularCochainMap ℤ ℤ m p x.1) ((-1 : ℤ) ^ m • ψ)) =
          cochainCup (LinearMap.mul ℤ ℤ) (m + 1) 2
            (singularCochainMap ℤ ℤ (m + 1) p (singularCoboundary ℤ B ℤ m x.1))
              ((-1 : ℤ) ^ (m + 1) • ψ)
        rw [singularCochainMap_cochainCup, coboundary_cup, map_zsmul (singularCoboundary ℤ E ℤ 2),
          hψ, map_zsmul, map_zsmul, map_zsmul, smul_smul, ← singularCochainMap_singularCoboundary,
          pow_succ, mul_neg_one, neg_zsmul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_zsmul,
          ← cochainCup_eq_cochainCupAux]
        abel
  app_mem U n x hx := by
    match n with
    | 0 => exact Submodule.zero_mem _
    | 1 => exact Submodule.zero_mem _
    | m + 2 =>
      exact ⟨mem_pairVanish_iff.2
          ((mem_pairVanish_iff.1 hx).cochainCupAux_left (LinearMap.mul ℤ ℤ) 3 (m + 3) ε),
        mem_pairVanish_iff.2 (((mem_pairVanish_iff.1 hx).singularCochainMap ℤ p).cochainCupAux_left
          (LinearMap.mul ℤ ℤ) 2 (m + 2) ((-1 : ℤ) ^ m • ψ))⟩

/-- Vanishing of a cochain of the base over a part. -/
theorem mem_base_iff {V : Set B} {n : ℕ} (x : relativeCochains ℤ B ℤ (∅ : Set B) n) :
    x ∈ pairVanish ℤ (ContinuousMap.id B) ∅ V n ↔
      singularCochainMap ℤ ℤ n (subsetInclusion V) x.1 = 0 :=
  mem_pairVanish_iff.trans
    ((isVanishingOn_iff_comp_singularSimplexMap (S := V) x.1).trans funext_iff.symm)

namespace SphereAtlas

variable {p : C(E, B)} (A : SphereAtlas p S) {V : Set B} {i : ℕ} (hV : V ⊆ A.U i)

/-- Vanishing of a cochain of the total space over a part of a chart domain. -/
theorem mem_total_iff {n : ℕ} (x : relativeCochains ℤ E ℤ (∅ : Set E) n) :
    x ∈ pairVanish ℤ p ∅ V n ↔ singularCochainMap ℤ ℤ n (A.chartMap hV) x.1 = 0 :=
  mem_pairVanish_iff.trans (A.isVanishingOn_preimage_iff hV x.1)

variable {w : singularCohomologyB ℤ S ℤ 2} {e₀ : S} {ψ : singularCochain E ℤ 2}
  {ε : singularCochain B ℤ 3}

omit A hV in
/-- In degrees below two a cocycle of a product with a sphere that vanishes along a section is a
coboundary, and zero in degree zero. -/
theorem classOf_eq_zero_of_low (hw : IsSphereClass ℤ 2 w e₀) {Y : Type} [TopologicalSpace Y]
    {j : ℕ} (hj : j < 2) {γ : singularCochain (Y × S) ℤ j}
    (hγ : γ ∈ singularCocyclesB ℤ (Y × S) ℤ j)
    (hs : singularCochainMap ℤ ℤ j (prodSection Y e₀) γ = 0) :
    (Submodule.Quotient.mk ⟨γ, hγ⟩ : singularCohomologyB ℤ (Y × S) ℤ j) = 0 := by
  obtain ⟨α, hα⟩ := hw.low Y j hj (Submodule.Quotient.mk ⟨γ, hγ⟩)
  have h := congrArg (singularCohomologyB.map ℤ ℤ j (prodSection Y e₀)) hα
  rw [singularCohomologyB.map_map, show (prodProjFst Y S).comp (prodSection Y e₀) =
    ContinuousMap.id Y from rfl, singularCohomologyB.map_id, LinearMap.id_apply,
    map_classOf (prodSection Y e₀) hγ hs (Submodule.zero_mem _)] at h
  refine hα.symm.trans ?_
  rw [show α = 0 from h]
  exact map_zero _

omit A hV in
/-- A product of a pulled back class with the class of the second factor is not pulled back,
unless the first factor is zero. -/
theorem classOf_eq_zero_of_product (hw : IsSphereClass ℤ 2 w e₀) {Y : Type} [TopologicalSpace Y]
    {m : ℕ} {a : singularCochain Y ℤ m} (ha : a ∈ singularCocyclesB ℤ Y ℤ m)
    {z : singularCochain Y ℤ (m + 2)} (hz : z ∈ singularCocyclesB ℤ Y ℤ (m + 2))
    {ω : singularCochain (Y × S) ℤ 2} (hω : ω ∈ singularCocyclesB ℤ (Y × S) ℤ 2)
    (hωw : (Submodule.Quotient.mk ⟨ω, hω⟩ : singularCohomologyB ℤ (Y × S) ℤ 2) =
      singularCohomologyB.map ℤ ℤ 2 (prodProjSnd Y S) w)
    (h : cochainCup (LinearMap.mul ℤ ℤ) m 2 (singularCochainMap ℤ ℤ m (prodProjFst Y S) a) ω -
      singularCochainMap ℤ ℤ (m + 2) (prodProjFst Y S) z ∈
        singularCoboundariesB ℤ (Y × S) ℤ (m + 2)) :
    (Submodule.Quotient.mk ⟨a, ha⟩ : singularCohomologyB ℤ Y ℤ m) = 0 := by
  let zc : singularCohomologyB ℤ Y ℤ (m + 2) := Submodule.Quotient.mk ⟨z, hz⟩
  refine hw.unique Y m (-zc) (Submodule.Quotient.mk ⟨a, ha⟩) ?_
  rw [map_neg, ← hωw, singularCohomologyB.map_mk]
  refine neg_add_eq_zero.2 ?_
  change singularCohomologyB.map ℤ ℤ (m + 2) (prodProjFst Y S) (Submodule.Quotient.mk ⟨z, hz⟩) = _
  rw [singularCohomologyB.map_mk]
  refine singularCohomologyB.mk_eq_mk_iff.2 ?_
  have h' := Submodule.neg_mem _ h
  rw [neg_sub] at h'
  exact h'

/-- The Gysin map is exact over a part of a chart domain. -/
theorem IsAngular.isExactAt_gysinHom_part (hV : V ⊆ A.U i) (hw : IsSphereClass ℤ 2 w e₀)
    (hψ : A.IsAngular w ψ ε) (n : ℕ) :
    (CochainSystem.cone (gysinHom hψ.coboundary hψ.closed)).IsExactAt V n := by
  obtain ⟨y, hω, hy, hωw⟩ := hψ.exists_local_form A hV hw
  set r := fun k => singularCochainMap ℤ ℤ k (subsetInclusion V) with hr
  set q := fun k => singularCochainMap ℤ ℤ k (A.chartMap hV) with hq
  set π := fun k => singularCochainMap ℤ ℤ k (prodProjFst ↥V S) with hπ
  set s := fun k => singularCochainMap ℤ ℤ k (prodSection ↥V e₀) with hs
  set ω := q 2 ψ - π 2 y with hωdef
  have hsπ : ∀ k x, s k (π k x) = x := fun k x => by
    rw [hs, hπ, cochainMap_map, show (prodProjFst ↥V S).comp (prodSection ↥V e₀) =
      ContinuousMap.id _ from rfl, singularCochainMap_id]
    rfl
  have hqp : ∀ k φ, q k (singularCochainMap ℤ ℤ k p φ) = π k (r k φ) := fun k φ =>
    A.chartMap_pullback hV φ
  have hqψ : q 2 ψ = π 2 y + ω := (add_sub_cancel _ _).symm
  have hdy : singularCoboundary ℤ ↥V ℤ 2 y = r 3 ε := hy
  refine CochainSystem.isExactAt_cone _ V ?_ ?_ ?_ ?_ n
  · rintro ⟨a, b⟩ ⟨-, h⟩
    refine ⟨(mem_base_iff a).2 ?_, trivial⟩
    have h' := (A.mem_total_iff hV _).1 h
    change q 0 (singularCochainMap ℤ ℤ 0 p a.1 - 0) = 0 at h'
    rw [sub_zero, hqp] at h'
    exact (hsπ 0 _).symm.trans ((congrArg (s 0) h').trans (map_zero _))
  · exact fun _ _ _ _ => trivial
  · rintro (_ | m) a b ha hb
    · exact ⟨0, trivial⟩
    let a₀ : singularCochain B ℤ m := a.1
    let b₁ : singularCochain B ℤ (m + 2) := b.1.1
    let b₂ : singularCochain E ℤ (m + 1) := b.2.1
    replace ha := (mem_base_iff _).1 ha
    have h1 := (mem_base_iff _).1 hb.1
    have h2 := (A.mem_total_iff hV _).1 hb.2
    change r (m + 1) (singularCoboundary ℤ B ℤ m a₀) = 0 at ha
    change r (m + 3) (cochainCup (LinearMap.mul ℤ ℤ) m 3 a₀ ε -
      singularCoboundary ℤ B ℤ (m + 2) b₁) = 0 at h1
    change q (m + 2) (cochainCup (LinearMap.mul ℤ ℤ) m 2 (singularCochainMap ℤ ℤ m p a₀)
        ((-1 : ℤ) ^ m • ψ) - (singularCochainMap ℤ ℤ (m + 2) p b₁ -
          singularCoboundary ℤ E ℤ (m + 1) b₂)) = 0 at h2
    rw [map_sub, singularCochainMap_cochainCup, singularCochainMap_singularCoboundary,
      sub_eq_zero] at h1
    rw [map_sub, map_sub, hqp, singularCochainMap_cochainCup, hqp, map_zsmul (q 2),
      map_zsmul, singularCochainMap_singularCoboundary, sub_eq_zero] at h2
    set a' := r m a₀
    set u := r (m + 2) b₁
    set v := q (m + 1) b₂
    have hda : singularCoboundary ℤ ↥V ℤ m a' = 0 := by
      rw [← singularCochainMap_singularCoboundary]
      exact ha
    set z := (-1 : ℤ) ^ m • u - cochainCup (LinearMap.mul ℤ ℤ) m 2 a' y with hz
    have hzc : singularCoboundary ℤ ↥V ℤ (m + 2) z = 0 := by
      rw [hz, map_sub, map_zsmul, ← h1, coboundary_cup, hda, map_zero, LinearMap.zero_apply,
        zero_add, hdy, sub_self]
    have hexact : cochainCup (LinearMap.mul ℤ ℤ) m 2 (π m a') ω - π (m + 2) z ∈
        singularCoboundariesB ℤ (↥V × S) ℤ (m + 2) := by
      refine mem_singularCoboundaries_succ_iff.2 ⟨-((-1 : ℤ) ^ m • v), ?_⟩
      rw [map_neg, map_zsmul, hωdef, hz, map_sub, map_sub, map_zsmul,
        singularCochainMap_cochainCup,
        show cochainCup (LinearMap.mul ℤ ℤ) m 2 (π m a') (q 2 ψ) =
          (-1 : ℤ) ^ m • ((-1 : ℤ) ^ m • cochainCup (LinearMap.mul ℤ ℤ) m 2 (π m a') (q 2 ψ))
          from by rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_zsmul], h2,
        zsmul_sub]
      abel
    have ha0 := classOf_eq_zero_of_product hw (mem_singularCocycles_iff.2 hda)
      (mem_singularCocycles_iff.2 hzc) hω hωw hexact
    rcases m with _ | j
    · refine ⟨0, ?_⟩
      change a - 0 ∈ pairVanish ℤ (ContinuousMap.id B) ∅ V 0
      rw [sub_zero]
      refine (mem_base_iff a).2 ?_
      exact mem_singularCoboundaries_zero_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 ha0)
    · obtain ⟨t, ht⟩ :=
        mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 ha0)
      refine ⟨toBase (extendByZero V t), (mem_base_iff _).2 ?_⟩
      change r (j + 1) (a₀ - singularCoboundary ℤ B ℤ j (extendByZero V t)) = 0
      rw [map_sub, singularCochainMap_singularCoboundary, restrict_extendByZero, ht,
        sub_self]
  · intro n c hc
    let cb : singularCochain B ℤ (n + 1) := c.1.1
    let ce : singularCochain E ℤ n := c.2.1
    have h1 := (mem_base_iff _).1 hc.1
    have h2 := (A.mem_total_iff hV _).1 hc.2
    change r (n + 2) (singularCoboundary ℤ B ℤ (n + 1) cb) = 0 at h1
    change q (n + 1) (singularCochainMap ℤ ℤ (n + 1) p cb -
      singularCoboundary ℤ E ℤ n ce) = 0 at h2
    rw [singularCochainMap_singularCoboundary] at h1
    rw [map_sub, hqp, singularCochainMap_singularCoboundary, sub_eq_zero] at h2
    set c₁ := r (n + 1) cb with hc₁
    set y₁ := s n (q n ce) with hy₁
    have hdy₁ : singularCoboundary ℤ ↥V ℤ n y₁ = c₁ := by
      rw [hy₁, ← singularCochainMap_singularCoboundary, ← h2]
      exact hsπ _ _
    set γ := q n ce - π n y₁ with hγ
    have hγc : γ ∈ singularCocyclesB ℤ (↥V × S) ℤ n := by
      rw [mem_singularCocycles_iff, hγ, map_sub, ← h2, ← singularCochainMap_singularCoboundary,
        hdy₁, sub_self]
    have hsγ : s n γ = 0 := by rw [hγ, map_sub, hsπ, ← hy₁, sub_self]
    rcases n with _ | _ | m
    · refine ⟨0, (toBase (extendByZero V y₁), 0),
        by rw [map_zero]; exact Submodule.zero_mem _, ?_, ?_⟩
      · refine (mem_base_iff _).2 ?_
        change r 1 (cb - 0 - singularCoboundary ℤ B ℤ 0 (extendByZero V y₁)) = 0
        rw [sub_zero, map_sub, singularCochainMap_singularCoboundary,
          restrict_extendByZero, hdy₁, ← hc₁, sub_self]
      · refine (A.mem_total_iff hV _).2 ?_
        change q 0 (ce - 0 - (singularCochainMap ℤ ℤ 0 p (extendByZero V y₁) - 0)) = 0
        rw [sub_zero, sub_zero, map_sub, hqp, restrict_extendByZero, ← hγ]
        exact mem_singularCoboundaries_zero_iff.1
          (singularCohomologyB.mk_eq_zero_iff.1 (classOf_eq_zero_of_low hw two_pos hγc hsγ))
    · obtain ⟨t, ht⟩ := mem_singularCoboundaries_succ_iff.1
        (singularCohomologyB.mk_eq_zero_iff.1 (classOf_eq_zero_of_low hw one_lt_two hγc hsγ))
      obtain ⟨t', ht'⟩ := A.exists_extension hV t
      refine ⟨0, (toBase (extendByZero V y₁), -toBase t'),
        by rw [map_zero]; exact Submodule.zero_mem _, ?_, ?_⟩
      · refine (mem_base_iff _).2 ?_
        change r 2 (cb - 0 - singularCoboundary ℤ B ℤ 1 (extendByZero V y₁)) = 0
        rw [sub_zero, map_sub, singularCochainMap_singularCoboundary,
          restrict_extendByZero, hdy₁, ← hc₁, sub_self]
      · refine (A.mem_total_iff hV _).2 ?_
        change q 1 (ce - 0 - (singularCochainMap ℤ ℤ 1 p (extendByZero V y₁) -
          singularCoboundary ℤ E ℤ 0 (-t'))) = 0
        rw [sub_zero, map_neg, sub_neg_eq_add, map_sub, map_add, hqp,
          singularCochainMap_singularCoboundary, restrict_extendByZero]
        rw [show q 0 t' = t from ht', ht]
        change q 1 ce - (π 1 y₁ + γ) = 0
        rw [hγ, add_sub_cancel, sub_self]
    · obtain ⟨α, β, hαβ⟩ := hw.exists_eq ↥V m (Submodule.Quotient.mk ⟨γ, hγc⟩)
      obtain ⟨α', rfl⟩ := singularCohomologyB.exists_mk_eq α
      obtain ⟨β', rfl⟩ := singularCohomologyB.exists_mk_eq β
      rw [← hωw, singularCohomologyB.map_mk, singularCohomologyB.map_mk, cupProductB_mk_mk] at hαβ
      obtain ⟨t, ht⟩ := mem_singularCoboundaries_succ_iff.1
        (singularCohomologyB.mk_eq_mk_iff.1 hαβ)
      change singularCoboundary ℤ (↥V × S) ℤ (m + 1) t =
        π (m + 2) α'.1 + cochainCup (LinearMap.mul ℤ ℤ) m 2 (π m β'.1) ω - γ at ht
      set e₁ := y₁ + α'.1 - cochainCup (LinearMap.mul ℤ ℤ) m 2 β'.1 y with he₁
      obtain ⟨t', ht'⟩ := A.exists_extension hV t
      refine ⟨toBase (extendByZero V ((-1 : ℤ) ^ m • β'.1)),
        (toBase (extendByZero V e₁), toBase t'), ?_, ?_, ?_⟩
      · refine (mem_base_iff _).2 ?_
        change r (m + 1) (singularCoboundary ℤ B ℤ m (extendByZero V ((-1 : ℤ) ^ m • β'.1))) = 0
        rw [singularCochainMap_singularCoboundary, restrict_extendByZero, map_zsmul,
          mem_singularCocycles_iff.1 β'.2, zsmul_zero]
      · refine (mem_base_iff _).2 ?_
        change r (m + 3) (cb - cochainCup (LinearMap.mul ℤ ℤ) m 3
          (extendByZero V ((-1 : ℤ) ^ m • β'.1)) ε -
            singularCoboundary ℤ B ℤ (m + 2) (extendByZero V e₁)) = 0
        rw [map_sub, map_sub, singularCochainMap_cochainCup, singularCochainMap_singularCoboundary,
          restrict_extendByZero, restrict_extendByZero, he₁, map_sub, map_add,
          hdy₁, mem_singularCocycles_iff.1 α'.2, coboundary_cup, mem_singularCocycles_iff.1 β'.2,
          map_zero, LinearMap.zero_apply, zero_add, add_zero, hdy, cochainCup_zsmul_left, ← hc₁]
        simp only [r]
        abel
      · refine (A.mem_total_iff hV _).2 ?_
        change q (m + 2) (ce - cochainCup (LinearMap.mul ℤ ℤ) m 2
          (singularCochainMap ℤ ℤ m p (extendByZero V ((-1 : ℤ) ^ m • β'.1)))
            ((-1 : ℤ) ^ m • ψ) - (singularCochainMap ℤ ℤ (m + 2) p (extendByZero V e₁) -
              singularCoboundary ℤ E ℤ (m + 1) t')) = 0
        rw [map_sub, map_sub, map_sub, singularCochainMap_cochainCup, hqp, hqp,
          singularCochainMap_singularCoboundary, show q (m + 1) t' = t from ht', ht,
          restrict_extendByZero, restrict_extendByZero, map_zsmul (q 2), map_zsmul (π m),
          cochainCup_zsmul_zsmul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_zsmul, he₁,
              map_sub, map_add, singularCochainMap_cochainCup, hqψ, map_add,
          hγ]
        abel

end SphereAtlas

end FurtherTheory

end
