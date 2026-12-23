import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantFibres
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.DirectImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocallyExact
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

/-!
# Sheaves that are constant on closed subspaces of a cover

Let a space be a smooth cover of a quotient stack, with connected fibres. If the inverse image of a
sheaf is the sheaf of the locally constant functions on a closed subspace, then it determines the
sheaf.

## Main definitions

* `WebsterWilliamson.QuotientStack.Map.IsConnectedCover F φ`: smooth covers with connected fibres.
* `WebsterWilliamson.QuotientStack.Map.IsComplement φ U Z`: the complement of an open substack is
  the zero set of some functions on the source.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsConnectedCover.faithful_inverseImage`: the inverse image is
  faithful.
* `WebsterWilliamson.QuotientStack.Map.IsConnectedCover.nonempty_iso`: the sheaves are isomorphic.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

section

variable {k : Type} [CommRing k] {T S : QuotientStack k}

/-- A smooth affine map, whose fibres are connected and have sections locally over algebras
over `F`. Every two points of a fibre over a field are joined by a family of points over an integral
domain. -/
structure Map.IsConnectedCover (F : Type) [CommRing F] [Algebra k F] (φ : Map T S) : Prop where
  exists_isUniversal (A : Type) [CommRing A] [Algebra k A] (y : S.Points A) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra A B) (_ : IsScalarTower k A B)
      (x : T.Points B) (t : S.Group B), Algebra.Smooth A B ∧ φ.IsUniversal y x t
  exists_path (L : Type) [Field L] [Algebra k L] (x y : T.Points L) (t : S.Group L)
    (h : t • φ.onPoints y = φ.onPoints x) : ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D)
      (_ : Algebra k D) (i : L →ₐ[k] D) (z : T.Points D) (s : S.Group D) (a b : D →ₐ[k] L),
        s • φ.onPoints z = φ.onPoints (mapPoint i x) ∧ a.comp i = .id k L ∧ b.comp i = .id k L ∧
          mapPoint a z = x ∧ mapGroup a s = 1 ∧ mapPoint b z = y ∧ mapGroup b s = t
  exists_section (A : Type) [CommRing A] [Algebra k A] [Algebra F A] [IsScalarTower k F A]
    (y : S.Points A) (P : PrimeSpectrum A) : ∃ c ∉ P.asIdeal,
      ∃ (x : T.Points (Localization.Away c)) (t : S.Group (Localization.Away c)),
        t • φ.onPoints x = mapPoint (IsScalarTower.toAlgHom k A (Localization.Away c)) y

/-- The complement of an open substack of the target is the set of the common zeros of some
functions on the source. -/
def Map.IsComplement (φ : Map T S) (U : OpenPart S) (Z : Set (SemiInvariant T)) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra k A] (x : T.Points A),
    φ.onPoints x ∈ U.1 A ↔ Ideal.span ((fun c : SemiInvariant T ↦ c.value x) '' Z) = ⊤

/-- The points of the complement over fields. -/
theorem Map.IsComplement.notMem_iff {φ : Map T S} {U : OpenPart S} {Z : Set (SemiInvariant T)}
    (hU : φ.IsComplement U Z) {L : Type} [Field L] [Algebra k L] (x : T.Points L) :
    φ.onPoints x ∉ U.1 L ↔ ∀ c ∈ Z, c.value x = 0 := by
  have h (I : Ideal L) : I ≠ ⊤ ↔ I = ⊥ :=
    ⟨(Ideal.eq_bot_or_top I).resolve_right, fun h ↦ h ▸ bot_ne_top⟩
  rw [hU L x, ← Ne, h, Ideal.span_eq_bot]
  exact Set.forall_mem_image

/-- Let `R` be the functions on the fibre product of the source of a connected cover with the image
of a point `x₀`. Then every prime ideal of `R` contains one that is contained in the image of the
same point under the diagonal `f`. -/
theorem Map.IsConnectedCover.exists_le {F : Type} [CommRing F] [Algebra k F] {φ : Map T S}
    (h : φ.IsConnectedCover F) {B R : Type} [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]
    {i : B →ₐ[k] R} {f : R →ₐ[k] B} {x : T.Points R} {x₀ : T.Points B} {t : S.Group R}
    (hR : ∀ {C : Type} [CommRing C] [Algebra k C] (g : B →ₐ[k] C) (y : T.Points C) (s : S.Group C),
      s • φ.onPoints y = mapPoint g (φ.onPoints x₀) → ∃! σ : R →ₐ[k] C,
        σ.comp i = g ∧ mapPoint σ x = y ∧ mapGroup σ t = s)
    (ht : t • φ.onPoints x = mapPoint i (φ.onPoints x₀)) (h₁ : f.comp i = .id k B)
    (h₂ : mapPoint f x = x₀) (h₃ : mapGroup f t = 1) (P : PrimeSpectrum R) :
    ∃ P' ≤ P, P' ≤ (P.comap i.toRingHom).comap f.toRingHom ∧
      P'.comap i.toRingHom = P.comap i.toRingHom := by
  let L := P.asIdeal.ResidueField
  let ψ : R →ₐ[k] L := IsScalarTower.toAlgHom k R L
  have hψ (a : R) : ψ a = 0 ↔ a ∈ P.asIdeal := Ideal.algebraMap_residueField_eq_zero
  have h₄ : mapGroup ψ t • φ.onPoints (mapPoint ψ x) = φ.onPoints (mapPoint (ψ.comp i) x₀) := by
    rw [φ.onPoints_mapPoint, φ.onPoints_mapPoint, ← mapPoint_smul, ht, mapPoint_comp]
  obtain ⟨D, _, _, _, e, z, s, a, b, hs, ha, hb, haz, has, hbz, hbs⟩ := h.exists_path L _ _ _ h₄
  rw [φ.onPoints_mapPoint, φ.onPoints_mapPoint, ← mapPoint_comp] at hs
  rw [φ.onPoints_mapPoint _ x₀] at h₄
  obtain ⟨Φ, ⟨h₅, h₆, h₇⟩, -⟩ := hR (e.comp (ψ.comp i)) z s hs
  have h₈ : b.comp Φ = ψ := by
    refine (hR (ψ.comp i) _ _ h₄).unique ⟨?_, ?_, ?_⟩ ⟨rfl, rfl, rfl⟩
    · rw [AlgHom.comp_assoc, h₅, ← AlgHom.comp_assoc, hb, AlgHom.id_comp]
    · rw [mapPoint_comp, h₆, hbz]
    · rw [mapGroup_comp, h₇, hbs]
  have h₉ : a.comp Φ = (ψ.comp i).comp f := by
    refine (hR (ψ.comp i) (mapPoint (ψ.comp i) x₀) 1 ?_).unique ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
    · rw [one_smul, φ.onPoints_mapPoint]
    · rw [AlgHom.comp_assoc, h₅, ← AlgHom.comp_assoc, ha, AlgHom.id_comp]
    · rw [mapPoint_comp, h₆, haz]
    · rw [mapGroup_comp, h₇, has]
    · rw [AlgHom.comp_assoc, h₁, AlgHom.comp_id]
    · rw [mapPoint_comp, h₂]
    · rw [mapGroup_comp, h₃, map_one]
  refine ⟨⟨RingHom.ker Φ, RingHom.ker_isPrime Φ⟩, fun y (hy : Φ y = 0) ↦ (hψ y).1 ?_,
    fun y (hy : Φ y = 0) ↦ (hψ (i (f y))).1 ?_, PrimeSpectrum.ext (Ideal.ext fun y ↦ ?_)⟩
  · exact congr($h₈ y).symm.trans ((congrArg b hy).trans (map_zero b))
  · exact congr($h₉ y).symm.trans ((congrArg a hy).trans (map_zero a))
  · refine Iff.trans (b := e (ψ (i y)) = 0) (.of_eq congr($h₅ y = 0)) ?_
    exact (map_eq_zero_iff e e.toRingHom.injective).trans (hψ _)

end

variable {k : Type} [Field k] [Fintype k] {T S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)
  {Z : Set (SemiInvariant T)}

/-- Let a morphism of charts have a retraction on the closed subschemes where some functions vanish,
and let every point specialise, together with its image under the retraction, from a third point.
Then the locally constant functions on the target are those on the source. -/
theorem bijective_map_of_retraction {p r : Chart T F} {f : p ⟶ r} (hl : p.level = r.level)
    {i : p.ring →+* r.ring} (hi : f.algHom.toRingHom.comp i = .id _)
    (h₁ : ∀ P ∈ r.locus Z, P.comap i ∈ p.locus Z)
    (h₂ : ∀ P ∈ r.locus Z, ∃ P' ∈ r.locus Z, P' ≤ P ∧ P' ≤ (P.comap i).comap f.algHom.toRingHom) :
    Function.Bijective ((locallyConstantSheaf F M θ Z).obj.map f.op) := by
  have h₃ : IsIso (homOfLE f.level_le) := ⟨homOfLE hl.ge, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩
  have h₄ : IsIso (M.map (homOfLE f.level_le).op) := inferInstance
  have h₅ : IsIso (θ ^ f.power).hom := Iso.isIso_hom _
  have h₆ : IsIso ((θ ^ f.power).hom.app (.op p.level)) := inferInstance
  have : IsIso (valueMap M θ f) := IsIso.comp_isIso
  let s := Chart.locusMap Z f
  let π : C(r.locus Z, p.locus Z) := ⟨fun P ↦ ⟨P.1.comap i, h₁ _ P.2⟩,
    ((PrimeSpectrum.continuous_comap _).comp continuous_subtype_val).subtype_mk _⟩
  have hπ (P : p.locus Z) : π (s P) = P := Subtype.ext <| by
    change (P.1.comap f.algHom.toRingHom).comap i = P.1
    rw [← PrimeSpectrum.comap_comp_apply, hi, PrimeSpectrum.comap_id]
  have key (t : LocallyConstant (r.locus Z) (M.obj (.op r.level))) (P : r.locus Z) :
      t P = t (s (π P)) := by
    obtain ⟨P', hP', h, h'⟩ := h₂ P.1 P.2
    have h₇ (Q : r.locus Z) (hQ : P' ≤ Q.1) : t ⟨P', hP'⟩ = t Q :=
      Specializes.mem_open (s := t ⁻¹' {t Q}) ((subtype_specializes_iff _ _).2 <|
        (PrimeSpectrum.le_iff_specializes _ _).1 hQ) (t.isLocallyConstant _) rfl
    exact (h₇ P h).symm.trans (h₇ (s (π P)) h')
  refine ⟨fun (t t' : LocallyConstant (r.locus Z) (M.obj (.op r.level))) h ↦
    LocallyConstant.ext fun P ↦ ?_, fun (t : LocallyConstant (p.locus Z) (M.obj (.op p.level))) ↦
      ⟨(t.comap π).map (inv (valueMap M θ f)), LocallyConstant.ext fun P ↦ ?_⟩⟩
  · rw [key t, key t']
    exact (ConcreteCategory.bijective_of_isIso (valueMap M θ f)).1 (DFunLike.congr_fun
      (F := LocallyConstant (p.locus Z) (M.obj (.op p.level))) h (π P))
  · refine (ConcreteCategory.congr_hom (IsIso.inv_hom_id (valueMap M θ f)) _).trans ?_
    exact congrArg t (hπ P)

omit [Fintype k] [Algebra.IsAlgebraic k F] in
theorem Map.IsConnectedCover.isSmooth {φ : Map T S} (h : φ.IsConnectedCover F) : φ.IsSmooth :=
  Map.IsSmooth.of_isUniversal fun A _ _ y ↦
    let ⟨B, _, _, _, _, x, t, _, hx⟩ := h.exists_isUniversal A y
    ⟨B, _, _, _, inferInstance, x, t, inferInstance, hx⟩

/-- A chart of a space is the fibre product with a chart of the target of a map. -/
structure Chart.IsFibreProduct {φ : Map T S} {hφ : φ.IsSmooth} {q : Chart S F} {r : Chart T F}
    (ε : (chartMap hφ).obj r ⟶ q) : Prop where
  power_eq : ε.power = 0
  level_eq : r.level = q.level
  existsUnique {C : Type} [CommRing C] [Algebra k C] (f : q.ring →ₐ[k] C) (x : T.Points C)
    (t : S.Group C) (h : t • φ.onPoints x = mapPoint f q.point) : ∃! σ : r.ring →ₐ[k] C,
      σ.comp ε.algHom = f ∧ mapPoint σ r.point = x ∧ mapGroup σ ε.translation = t

variable [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)] {φ : Map T S}

namespace Map.IsConnectedCover

variable (h : φ.IsConnectedCover F)

include h

/-- The fibre products with the charts of the target are charts of the source. -/
theorem exists_adjunction : ∃ (v : Chart S F ⥤ Chart T F) (adj : chartMap h.isSmooth ⊣ v),
    ∀ q, Chart.IsFibreProduct (hφ := h.isSmooth) (adj.counit.app q) := by
  have key (q : Chart S F) : ∃ (r : Chart T F) (ε : (chartMap h.isSmooth).obj r ⟶ q),
      (∀ p, Function.Bijective fun f : p ⟶ r ↦ (chartMap h.isSmooth).map f ≫ ε) ∧
        Chart.IsFibreProduct ε := by
    obtain ⟨B, _, _, _, _, x, t, _, hx⟩ := h.exists_isUniversal q.ring q.point
    let : Algebra F B := Algebra.compHom B (algebraMap F q.ring)
    have : IsScalarTower F q.ring B := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower k F B := .of_algebraMap_eq fun c ↦
      (IsScalarTower.algebraMap_apply k q.ring B c).trans
        (congrArg _ (IsScalarTower.algebraMap_apply k F q.ring c))
    have : Algebra.FiniteType F B := .trans (S := q.ring) inferInstance inferInstance
    refine ⟨hx.chart, hx.projection h.isSmooth, hx.bijective_projection h.isSmooth, rfl, rfl,
      fun f x' t' h' ↦ ?_⟩
    obtain ⟨⟨σ, g⟩, ⟨h₁, h₂, h₃⟩, h₄⟩ := hx.existsUnique f x' t' h'
    obtain rfl : g = 1 := Subsingleton.elim _ _
    refine ⟨σ, ⟨h₁, h₂.symm.trans (one_smul _ _), ?_⟩, fun τ ⟨e₁, e₂, e₃⟩ ↦
      congr($(h₄ (τ, 1) ⟨e₁, (one_smul _ _).trans e₂.symm, ?_⟩).1)⟩
    · rwa [map_one, mul_one] at h₃
    · rw [map_one, mul_one]
      exact e₃
  choose v ε hε hv using key
  refine ⟨_, chartAdjunction _ ε hε, fun q ↦ ?_⟩
  have h₁ : (chartAdjunction h.isSmooth ε hε).counit.app q = ε q :=
    (congrArg (· ≫ ε q) ((chartMap h.isSmooth).map_id _)).trans (Category.id_comp _)
  rw [h₁]
  exact hv q

omit [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)] in
/-- The fibre product with a chart of the target covers the chart. -/
theorem generate_counit_mem {v : Chart S F ⥤ Chart T F} {adj : chartMap h.isSmooth ⊣ v}
    (hv : ∀ q, Chart.IsFibreProduct (hφ := h.isSmooth) (adj.counit.app q)) (q : Chart S F) :
    Sieve.generate (Presieve.singleton (adj.counit.app q)) ∈ etaleTopology S F q := fun P ↦ by
  let ε := adj.counit.app q
  obtain ⟨c, hc, y, t, ht⟩ := h.exists_section q.ring q.point P
  have : Algebra.Etale q.ring (Localization.Away c) := .of_isLocalizationAway c
  let q' : Chart S F := q.ofEtale (Localization.Away c)
  let f : q' ⟶ q := q.ofEtaleMap (Localization.Away c)
  let e : Localization.Away c →ₐ[k] q'.ring := ⟨RingHom.id _, fun _ ↦ rfl⟩
  have h₁ : mapGroup e t • φ.onPoints (mapPoint e y) = mapPoint f.algHom q.point := by
    rw [φ.onPoints_mapPoint, ← mapPoint_smul, ht, ← mapPoint_comp]
    rfl
  obtain ⟨σ, ⟨h₂, h₃, h₄⟩, -⟩ := (hv q).existsUnique f.algHom _ _ h₁
  have h₅ : (mapGroup e t)⁻¹ • q'.point = mapPoint σ (φ.onPoints (v.obj q).point) := by
    rw [inv_smul_eq_iff, ← φ.onPoints_mapPoint, h₃, h₁]
    rfl
  have h₆ (d : F) : σ (algebraMap F _ ((Chart.frobenius k F ^ (0 : ℤ)) d)) = algebraMap F _ d := by
    have h₇ := ε.algHom_frobenius d
    rw [(hv q).power_eq] at h₇
    exact (congrArg σ h₇.symm).trans (congr($h₂ _).trans (f.algHom_frobenius _))
  let a : q' ⟶ (chartMap h.isSmooth).obj (v.obj q) := .mk σ 0 h₆ _ h₅ (hv q).level_eq.ge
  refine ⟨q', f, ⟨_, a, ε, ⟨⟩, Chart.Hom.ext h₂ ?_ ?_⟩, q.isEtale_ofEtaleMap _, ?_⟩
  · exact (zero_add _).trans (hv q).power_eq
  · exact (congrArg (· * (mapGroup e t)⁻¹) h₄).trans (mul_inv_cancel _)
  · exact (PrimeSpectrum.localization_away_comap_range (Localization.Away c) c).ge hc

omit [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)] in
/-- Sections of a sheaf are equal, if they are on the fibre product with the chart. -/
theorem section_ext {v : Chart S F ⥤ Chart T F} {adj : chartMap h.isSmooth ⊣ v}
    (hv : ∀ q, Chart.IsFibreProduct (hφ := h.isSmooth) (adj.counit.app q))
    (Y : Charts.WeilSheaf S F R) {q : Chart S F} {x y : Y.obj.obj (.op q)}
    (hxy : Y.obj.map (adj.counit.app q).op x = Y.obj.map (adj.counit.app q).op y) : x = y := by
  have key {p : Chart S F} (a : p ⟶ (chartMap h.isSmooth).obj (v.obj q)) :
      Y.obj.map (a ≫ adj.counit.app q).op x = Y.obj.map (a ≫ adj.counit.app q).op y := by
    rw [op_comp, Y.obj.map_comp]
    exact congrArg (Y.obj.map a.op) hxy
  refine StatementNotions.WebsterWilliamson.section_ext _ (h.generate_counit_mem hv q)
    fun q' f hf ↦ ?_
  obtain ⟨_, a, _, ⟨⟩, rfl⟩ := hf
  exact key a

variable (R) in
/-- The inverse image of sheaves is faithful. -/
theorem faithful_inverseImage : (inverseImage (F := F) h.isSmooth R).Faithful where
  map_injective {X Y u v} huv := by
    obtain ⟨w, adj, hw⟩ := h.exists_adjunction
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦
      ModuleCat.hom_ext (LinearMap.ext fun x ↦ h.section_ext hw Y ?_)))
    have key (s : X ⟶ Y) : Y.obj.map (adj.counit.app q.unop).op (s.hom.app q x) =
        ((inverseImage h.isSmooth R).map s).hom.app (.op (w.obj q.unop))
          (X.obj.map (adj.counit.app q.unop).op x) :=
      (ConcreteCategory.congr_hom (s.hom.naturality (adj.counit.app q.unop).op) x).symm
    exact (key u).trans (huv ▸ (key v).symm)

/-- The sheaf of the locally constant functions on a closed subspace that comes from the target is
the inverse image of its direct image. -/
theorem isIso_counit {U : OpenPart S} (hU : φ.IsComplement U Z) {v : Chart S F ⥤ Chart T F}
    (adj : chartMap h.isSmooth ⊣ v)
    (hv : ∀ q, Chart.IsFibreProduct (hφ := h.isSmooth) (adj.counit.app q)) :
    IsIso ((adjointSectionsAdjunction R adj).counit.app (locallyConstantSheaf F M θ Z)) := by
  have : IsIso ((sheafToPresheaf _ _).map
      ((adjointSectionsAdjunction R adj).counit.app (locallyConstantSheaf F M θ Z))) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun p ↦ (ConcreteCategory.isIso_iff_bijective _).2 ?_
    change Function.Bijective ((locallyConstantSheaf F M θ Z).obj.map (adj.unit.app p.unop).op)
    let q := (chartMap h.isSmooth).obj p.unop
    let r := v.obj q
    let f : p.unop ⟶ r := adj.unit.app p.unop
    let ε : (chartMap h.isSmooth).obj r ⟶ q := adj.counit.app q
    let i : p.unop.ring →ₐ[k] r.ring := ε.algHom
    have hf : (chartMap h.isSmooth).map f ≫ ε = 𝟙 q := adj.left_triangle_components _
    have h₁ : f.algHom.comp i = .id k _ := congr(($hf).algHom)
    have h₂ : mapGroup f.algHom ε.translation = 1 := by
      have h₃ : mapGroup f.algHom ε.translation * φ.onGroup _ f.translation = 1 :=
        congr(($hf).translation)
      rwa [Subsingleton.elim f.translation 1, map_one, mul_one] at h₃
    have h₃ : mapPoint f.algHom r.point = p.unop.point := by
      rw [← f.translation_smul, Subsingleton.elim f.translation 1, one_smul]
    have h₄ {A : Type} [CommRing A] [Algebra k A] (ψ : r.ring →ₐ[k] A) :
        mapGroup ψ ε.translation • φ.onPoints (mapPoint ψ r.point) =
          φ.onPoints (mapPoint (ψ.comp i) p.unop.point) :=
      (congrArg (mapGroup ψ ε.translation • ·) (φ.onPoints_mapPoint ψ r.point)).trans
        ((mapPoint_smul ψ _ _).symm.trans ((congrArg (mapPoint ψ) ε.translation_smul).trans
          ((mapPoint_comp ψ i q.point).symm.trans (φ.onPoints_mapPoint _ _).symm)))
    -- the common zeros on the fibre product are the preimage of those on the chart
    have key (P : PrimeSpectrum r.ring) :
        P ∈ r.locus Z ↔ P.comap i.toRingHom ∈ p.unop.locus Z := by
      let ψ : r.ring →ₐ[k] P.asIdeal.ResidueField := IsScalarTower.toAlgHom k r.ring _
      have hψ (a : r.ring) : ψ a = 0 ↔ a ∈ P.asIdeal := Ideal.algebraMap_residueField_eq_zero
      have h₅ : P ∈ r.locus Z ↔ ∀ c ∈ Z, c.value (mapPoint ψ r.point) = 0 :=
        forall₂_congr fun c _ ↦ by rw [← c.map_value, hψ]
      have h₆ : P.comap i.toRingHom ∈ p.unop.locus Z ↔
          ∀ c ∈ Z, c.value (mapPoint (ψ.comp i) p.unop.point) = 0 :=
        forall₂_congr fun c _ ↦ by
          rw [← c.map_value]
          exact (hψ _).symm
      rw [h₅, h₆, ← hU.notMem_iff, ← hU.notMem_iff, ← h₄ ψ, (U.1 _).smul_mem_iff']
    refine bijective_map_of_retraction M θ (hv q).level_eq.symm (i := i.toRingHom)
      (RingHom.ext fun a ↦ congr($h₁ a)) (fun P ↦ (key P).1) fun (P : PrimeSpectrum r.ring) hP ↦ ?_
    obtain ⟨P', h₅, h₆, h₇⟩ := h.exists_le (hv q).existsUnique ε.translation_smul h₁ h₃ h₂ P
    exact ⟨P', (key P').2 (h₇ ▸ (key P).1 hP), h₅, h₆⟩
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

/-- Two sheaves are isomorphic, if their inverse images are the sheaf of the locally constant
functions on the same closed subspace. -/
theorem nonempty_iso {U : OpenPart S} (hU : φ.IsComplement U Z) {X Y : Charts.WeilSheaf S F R}
    (e : (inverseImage h.isSmooth R).obj X ≅ locallyConstantSheaf F M θ Z)
    (e' : (inverseImage h.isSmooth R).obj Y ≅ locallyConstantSheaf F M θ Z) : Nonempty (X ≅ Y) := by
  obtain ⟨v, a, hv⟩ := h.exists_adjunction
  let adj := adjointSectionsAdjunction R a
  have := h.isIso_counit M θ hU a hv
  have := h.faithful_inverseImage R
  have key {X : Charts.WeilSheaf S F R}
      (e : (inverseImage h.isSmooth R).obj X ≅ locallyConstantSheaf F M θ Z) :
      IsIso (adj.homEquiv X _ e.hom) := by
    have h₁ : (inverseImage h.isSmooth R).map (adj.homEquiv X _ e.hom) ≫ adj.counit.app _ = e.hom :=
      (adj.homEquiv_counit ..).symm.trans ((adj.homEquiv X _).symm_apply_apply _)
    have : IsIso ((inverseImage h.isSmooth R).map (adj.homEquiv X _ e.hom)) := by
      rw [← IsIso.eq_comp_inv] at h₁
      rw [h₁]
      infer_instance
    exact isIso_of_reflects_iso _ (inverseImage h.isSmooth R)
  have := key e
  have := key e'
  exact ⟨asIso (adj.homEquiv X _ e.hom) ≪≫ (asIso (adj.homEquiv Y _ e'.hom)).symm⟩

end Map.IsConnectedCover

end WebsterWilliamson.QuotientStack
