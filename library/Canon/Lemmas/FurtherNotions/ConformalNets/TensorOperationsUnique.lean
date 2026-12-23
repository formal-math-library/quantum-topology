/-
The monoidal structures of the operations on nets, defects and sectors are determined.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.VacuumFusionObjects
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.VacuumTensor
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.TensorOperations

/-!
# The monoidal structures of the operations are determined

A symmetric monoidal structure on a functor is determined by the comparisons of tensor products.
Structure functors of nets, defects and sectors that respect the factors of tensor products have
prescribed comparisons. So the underlying functors determine them as symmetric monoidal functors.

## Main results

* `FieldTheoryResults.braided_eq_of_δ`: equality of symmetric monoidal structures.
* `FurtherNotions.ConformalNets.hasTensorOperations_unique`: the structure functors are determined.
-/

open CategoryTheory MonoidalCategory
open Functor.OplaxMonoidal (δ)

noncomputable section

namespace FieldTheoryResults

universe u v

variable {A B : Type u} [Category.{v} A] [Category.{v} B] [MonoidalCategory A]
  [BraidedCategory A] [MonoidalCategory B] [BraidedCategory B] {F : A ⥤ B}

/-- Two braided structures on a functor with the same comparisons of tensor products are equal. -/
theorem braided_eq_of_δ {a b : F.Braided}
    (h : ∀ x y, a.toMonoidal.toOplaxMonoidal.δ x y = b.toMonoidal.toOplaxMonoidal.δ x y) :
    a = b := by
  have hμ : ∀ x y, a.toLaxMonoidal.μ x y = b.toLaxMonoidal.μ x y := fun x y => by
    have h₁ : a.toLaxMonoidal.μ x y ≫ a.toMonoidal.toOplaxMonoidal.δ x y = 𝟙 _ :=
      a.toMonoidal.μ_δ x y
    have h₂ : b.toMonoidal.toOplaxMonoidal.δ x y ≫ b.toLaxMonoidal.μ x y = 𝟙 _ :=
      b.toMonoidal.δ_μ x y
    rw [← Category.comp_id (a.toLaxMonoidal.μ x y), ← h₂, ← h, reassoc_of% h₁]
  refine ConcreteTwoCategory.braided_eq ?_ hμ
  -- the two comparisons of units agree after a product with the value at the unit
  have hε : a.toLaxMonoidal.ε ▷ F.obj (𝟙_ A) = b.toLaxMonoidal.ε ▷ F.obj (𝟙_ A) := by
    have h₁ := a.toLaxMonoidal.left_unitality (𝟙_ A)
    have h₂ := b.toLaxMonoidal.left_unitality (𝟙_ A)
    have : IsIso (b.toLaxMonoidal.μ (𝟙_ A) (𝟙_ A)) :=
      ⟨_, b.toMonoidal.μ_δ _ _, b.toMonoidal.δ_μ _ _⟩
    rw [h₁, hμ] at h₂
    exact (cancel_mono _).1 h₂
  have : IsIso a.toLaxMonoidal.ε := ⟨_, a.toMonoidal.ε_η, a.toMonoidal.η_ε⟩
  have h' := (cancel_mono _).1 ((whisker_exchange a.toLaxMonoidal.ε a.toLaxMonoidal.ε).symm.trans
    ((congrArg (_ ≫ ·) hε).trans (whisker_exchange b.toLaxMonoidal.ε a.toLaxMonoidal.ε)))
  rw [← cancel_epi (ρ_ (𝟙_ B)).hom, ← rightUnitor_naturality, ← rightUnitor_naturality, h']

end FieldTheoryResults

open ConformalNet VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor FieldTheoryResults FieldTheoryResults.ConformalNets
open BiInterval (standard)
open FieldTheoryResults.ConcreteTwoCategory (smc Hom pullback)

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section Comparison

variable {X Y Z : smc.{1, 0}.Obj} {J J' : X ⟶ Y} {x y z : X.carrier}

/-- A symmetric monoidal functor is determined by its functor and its comparisons. -/
theorem eq_of_comparison (hF : J.toFunctor = J'.toFunctor)
    (h : ∀ x y, ∃ (z : X.carrier) (κ : z ⟶ tensor X x y),
      IsIso κ ∧ HEq (comparison J κ) (comparison J' κ)) : J = J' := by
  obtain ⟨F, a⟩ := J
  obtain ⟨F', b⟩ := J'
  obtain rfl : F = F' := hF
  let := X.str.monoidal
  let := X.str.symmetric
  let := Y.str.monoidal
  let := Y.str.symmetric
  refine congrArg (Hom.mk F) (braided_eq_of_δ (F := F) fun x y => ?_)
  obtain ⟨z, κ, _, hκ⟩ := h x y
  exact (cancel_epi (F.map κ)).1 (eq_of_heq hκ)

/-- The comparisons of two functors have the same value by `K`, when their composites with `K`
agree. -/
theorem map_eq_of_comparison (hF : J.toFunctor = J'.toFunctor) {K : Y ⟶ Z} (h : J ≫ K = J' ≫ K)
    {κ : z ⟶ tensor X x y} {w w' : Y.carrier} {f f' : w ⟶ w'} (hw : Hom.obj J z = w)
    (hw' : tensor Y (Hom.obj J x) (Hom.obj J y) = w') (hf : HEq (comparison J κ) f)
    (hf' : HEq (comparison J' κ) f') : Hom.map K f = Hom.map K f' := by
  obtain ⟨F, a⟩ := J
  obtain ⟨F', b⟩ := J'
  obtain rfl : F = F' := hF
  subst hw hw'
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hf'
  let := X.str.monoidal
  let := X.str.symmetric
  let := Y.str.monoidal
  let := Y.str.symmetric
  let := Z.str.monoidal
  let := Z.str.symmetric
  let : K.toFunctor.Braided := K.str
  have h₁ : HEq (comparison (Hom.mk F a ≫ K) κ) (comparison (Hom.mk F b ≫ K) κ) := by rw [h]
  have h₂ (c : F.Braided) : comparison (Hom.mk F c ≫ K) κ =
      K.toFunctor.map (comparison (Hom.mk F c) κ) ≫ δ K.toFunctor (F.obj x) (F.obj y) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (K.toFunctor.map_comp _ _).symm) :)
  exact (cancel_mono (δ K.toFunctor (F.obj x) (F.obj y))).1
    ((h₂ a).symm.trans ((eq_of_heq h₁).trans (h₂ b)))

/-- A symmetric monoidal functor that keeps tensor products. -/
abbrev IsStrict (f : X ⟶ Y) : Prop :=
  letI := X.str.monoidal
  letI := X.str.symmetric
  letI := Y.str.monoidal
  letI := Y.str.symmetric
  letI : f.toFunctor.Braided := f.str
  IsStrictlyMonoidal f.toFunctor

/-- A composite of such functors is one. -/
theorem isStrict_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsStrict f) (hg : IsStrict g) :
    IsStrict (f ≫ g) := by
  let := X.str.monoidal
  let := X.str.symmetric
  let := Y.str.monoidal
  let := Y.str.symmetric
  let := Z.str.monoidal
  let := Z.str.symmetric
  let : f.toFunctor.Braided := f.str
  let : g.toFunctor.Braided := g.str
  exact IsStrictlyMonoidal.comp (F := f.toFunctor) (G := g.toFunctor)

/-- Over such functors two pairs have a pair of tensor products. -/
theorem exists_isTensorPair {f : X ⟶ Z} {g : Y ⟶ Z} [IsIsofibration g.toFunctor] (hf : IsStrict f)
    (hg : IsStrict g) (x y : (pullback f g).carrier) :
    ∃ (h : Hom.obj f (tensor X x.fst y.fst) = Hom.obj g (tensor Y x.snd y.snd))
      (κ : (⟨tensor X x.fst y.fst, tensor Y x.snd y.snd, h⟩ : (pullback f g).carrier) ⟶
        tensor (pullback f g) x y), IsIso κ ∧ IsTensorPair f g κ := by
  let := X.str.monoidal
  let := X.str.symmetric
  let := Y.str.monoidal
  let := Y.str.symmetric
  let := Z.str.monoidal
  let := Z.str.symmetric
  let : f.toFunctor.Braided := f.str
  let : g.toFunctor.Braided := g.str
  exact ⟨_, (StrictPullback.tensorIso x y).inv, (StrictPullback.tensorIso x y).isIso_inv,
    ⟨⟨rfl, (congrArg (· ≫ _) (StrictPullback.μ_fst x y).symm).trans
        (Functor.Monoidal.μ_δ (StrictPullback.π₁ f.toFunctor g.toFunctor) x y)⟩,
      ⟨rfl, (congrArg (· ≫ _) (StrictPullback.μ_snd x y).symm).trans
        (Functor.Monoidal.μ_δ (StrictPullback.π₂ f.toFunctor g.toFunctor) x y)⟩⟩⟩

end Comparison

/-- The splitting of a standard form over a tensor product of algebras is unique. -/
theorem isTensorStandard_unique {N N₁ N₂ : VonNeumannAlgCat.{0}}
    {e : NormalStarAlgHom N.alg (spatialTensor N₁.alg N₂.alg)} {S₁ : StandardForm N₁.alg}
    {S₂ : StandardForm N₂.alg} {S : StandardForm N.alg}
    {w w' : S.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space} (he : Function.Bijective e.toStarAlgHom)
    (hw : IsTensorStandard e w) (hw' : IsTensorStandard e w') : w = w' :=
  LinearIsometryEquiv.ext fun v => ((hw.canonicalUnitary_apply he hw' (IsTensorMap.id he)
    (isCanonicalUnitary_id _) (isCanonicalUnitary_id _) (isCanonicalUnitary_id _) v).trans
      (DFunLike.congr_fun HilbertTensor.map_one (w v))).symm

/-- A sector with an intertwiner to a tensor product of sectors is one. -/
theorem isTensor_of_hom {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P}
    {σ : Net.TensorProduct B B' Q} {D E : BicolouredNet A B} {D' E' : BicolouredNet A' B'}
    {F G : BicolouredNet P Q} {φ : BicolouredNet.TensorProduct τ σ D D' F}
    {ψ : BicolouredNet.TensorProduct τ σ E E' G} {H : Sector D E} {K : Sector D' E'}
    {L L' : Sector F G} {U : L'.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space}
    (hU : Sector.IsTensor φ ψ H K L' U) {V : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space}
    (c : Sector.Hom L L') (hc : ∀ v, U (c.toCLM v) = V v) : Sector.IsTensor φ ψ H K L V := by
  have key {a : L.space →L[ℂ] L.space} {b : L'.space →L[ℂ] L'.space}
      {t : HilbertTensor H.space K.space →L[ℂ] HilbertTensor H.space K.space}
      (h : c.toCLM ∘L a = b ∘L c.toCLM) {v : L.space}
      (ht : U (b (c.toCLM v)) = t (U (c.toCLM v))) : V (a v) = t (V v) := by
    rw [← hc, ← hc, ← ht]
    exact congrArg U (DFunLike.congr_fun h v)
  exact ⟨fun J h z v => ⟨fun x hx => key (c.comm_white J h z) ((hU.1 J h z _).1 x hx),
      fun x hx => key (c.comm_white J h z) ((hU.1 J h z _).2 x hx)⟩,
    fun J h z v => ⟨fun x hx => key (c.comm_black J h z) ((hU.2.1 J h z _).1 x hx),
      fun x hx => key (c.comm_black J h z) ((hU.2.1 J h z _).2 x hx)⟩,
    fun I h z v => ⟨fun x hx => key (c.comm_upper I h z) ((hU.2.2.1 I h z _).1 x hx),
      fun x hx => key (c.comm_upper I h z) ((hU.2.2.1 I h z _).2 x hx)⟩,
    fun I h z v => ⟨fun x hx => key (c.comm_lower I h z) ((hU.2.2.2 I h z _).1 x hx),
      fun x hx => key (c.comm_lower I h z) ((hU.2.2.2 I h z _).2 x hx)⟩⟩

variable {T : SpatialTensor} {O : FieldTheoryResults.ConformalNets.Operations} {X Y : DefectObj}
  {V V' : (O.vacuum (T.defect X Y)).sector.space ≃ₗᵢ[ℂ]
    HilbertTensor (O.vacuum X.defect).sector.space (O.vacuum Y.defect).sector.space}

/-- The reading of the vacuum sector of a tensor product is unique. -/
theorem IsVacuumTensor.unique (h : IsVacuumTensor T O X Y V) (h' : IsVacuumTensor T O X Y V') :
    V = V' := by
  obtain ⟨w, hw, hV⟩ := h
  obtain ⟨w', hw', hV'⟩ := h'
  obtain rfl := isTensorStandard_unique ((T.product₁ X Y).bijective standard) hw hw'
  let g (V : (O.vacuum (T.defect X Y)).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vacuum X.defect).sector.space (O.vacuum Y.defect).sector.space) :=
    ((w.symm.trans (O.vacuumIso (T.defect X Y))).trans V).toLinearIsometry.toContinuousLinearMap
  refine LinearIsometryEquiv.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (O.vacuumIso _).surjective v
  obtain ⟨t, rfl⟩ := w.symm.surjective v
  exact DFunLike.congr_fun (HilbertTensor.ext (f := g V) (g := g V') fun a b =>
    (hV a b).trans (hV' a b).symm) t

/-- It makes the vacuum sector a tensor product of sectors. -/
theorem IsVacuumTensor.isTensor (h : IsVacuumTensor T O X Y V) :
    Sector.IsTensor (T.product₁ X Y) (T.product₁ X Y) (O.vacuum X.defect).sector
      (O.vacuum Y.defect).sector (O.vacuum (T.defect X Y)).sector V := by
  obtain ⟨w, hw, hV⟩ := h
  let H : SectorObj := ⟨_, _, _, _, O.vacuum X.defect⟩
  let K : SectorObj := ⟨_, _, _, _, O.vacuum Y.defect⟩
  obtain ⟨Θ, -, -, hΘ⟩ := exists_vacuum_tensor (T.net _ _).isConformal (T.net _ _).isConformal
    (T.defect X Y).isDefect hw (O.isBimoduleUnitary_vacuumIso X.defect)
    (O.isBimoduleUnitary_vacuumIso Y.defect) (O.isBimoduleUnitary_vacuumIso (T.defect X Y))
    (T.isTensor H K)
  let g :=
    ((w.symm.trans (O.vacuumIso (T.defect X Y))).trans V).toLinearIsometry.toContinuousLinearMap
  have hg : map ((O.vacuumIso X.defect).toContinuousLinearEquiv : _ →L[ℂ] _)
      ((O.vacuumIso Y.defect).toContinuousLinearEquiv : _ →L[ℂ] _) = g :=
    HilbertTensor.ext fun a b => (map_tensorVector _ _ a b).trans (hV a b).symm
  refine isTensor_of_hom (T.isTensor H K) Θ fun v => ?_
  obtain ⟨v, rfl⟩ := (O.vacuumIso _).surjective v
  obtain ⟨t, rfl⟩ := w.symm.surjective v
  exact (hΘ _).trans ((congrArg _ (w.apply_symm_apply t)).trans (DFunLike.congr_fun hg t))

section Cells

variable (T)

/-- The source of a defect, as a symmetric monoidal functor. -/
abbrev srcHom : T.defectObj ⟶ T.netObj := ⟨DefectObj.srcFunctor, T.srcBraided⟩

/-- The target of a defect. -/
abbrev tgtHom : T.defectObj ⟶ T.netObj := ⟨DefectObj.tgtFunctor, T.tgtBraided⟩

/-- The upper defect of a sector. -/
abbrev upperHom : T.sectorObj ⟶ T.defectObj := ⟨SectorObj.upperFunctor, T.upperBraided⟩

/-- The lower defect of a sector. -/
abbrev lowerHom : T.sectorObj ⟶ T.defectObj := ⟨SectorObj.lowerFunctor, T.lowerBraided⟩

/-- The four functors keep tensor products. -/
theorem isStrict_cells :
    (IsStrict (srcHom T) ∧ IsStrict (tgtHom T)) ∧ IsStrict (upperHom T) ∧ IsStrict (lowerHom T) :=
  ⟨⟨@IsStrictlyMonoidal.mk _ _ _ _ T.monoidalDefect T.monoidalNet _ T.srcBraided.toMonoidal rfl
        (fun _ _ => rfl) rfl fun _ _ => rfl,
      @IsStrictlyMonoidal.mk _ _ _ _ T.monoidalDefect T.monoidalNet _ T.tgtBraided.toMonoidal rfl
        (fun _ _ => rfl) rfl fun _ _ => rfl⟩,
    @IsStrictlyMonoidal.mk _ _ _ _ T.monoidalSector T.monoidalDefect _ T.upperBraided.toMonoidal rfl
      (fun _ _ => rfl) rfl fun _ _ => rfl,
    @IsStrictlyMonoidal.mk _ _ _ _ T.monoidalSector T.monoidalDefect _ T.lowerBraided.toMonoidal rfl
      (fun _ _ => rfl) rfl fun _ _ => rfl⟩

end Cells

variable {X : smc.{1, 0}.Obj} {x y z : X.carrier} {κ : z ⟶ tensor X x y}

/-- Two functors to defects have the same comparison, when they agree after source and target and
the comparisons have the same maps. -/
theorem heq_comparison_defect {J J' : X ⟶ T.defectObj} (hF : J.toFunctor = J'.toFunctor)
    (hs : J ≫ srcHom T = J' ≫ srcHom T) (ht : J ≫ tgtHom T = J' ≫ tgtHom T) {D E : DefectObj}
    {f g : D ⟶ E} (hD : Hom.obj J z = D) (hE : tensor T.defectObj (Hom.obj J x) (Hom.obj J y) = E)
    (hf : HEq (comparison J κ) f) (hg : HEq (comparison J' κ) g)
    (h : ∀ I, f.iso.hom I = g.iso.hom I) : HEq (comparison J κ) (comparison J' κ) :=
  hf.trans (.trans (heq_of_eq (DefectHom.ext (map_eq_of_comparison hF hs hD hE hf hg)
    (map_eq_of_comparison hF ht hD hE hf hg) fun I z =>
      congrArg (fun φ : NormalStarAlgHom _ _ => φ z) (h I))) hg.symm)

/-- So do two functors to sectors, when they agree after both defects and the comparisons have the
same operator. -/
theorem heq_comparison_sector {J J' : X ⟶ T.sectorObj} (hF : J.toFunctor = J'.toFunctor)
    (hu : J ≫ upperHom T = J' ≫ upperHom T) (hl : J ≫ lowerHom T = J' ≫ lowerHom T)
    {H K : SectorObj} {f g : H ⟶ K} (hH : Hom.obj J z = H)
    (hK : tensor T.sectorObj (Hom.obj J x) (Hom.obj J y) = K) (hf : HEq (comparison J κ) f)
    (hg : HEq (comparison J' κ) g) (h : f.toCLM = g.toCLM) :
    HEq (comparison J κ) (comparison J' κ) :=
  hf.trans (.trans (heq_of_eq (SectorObj.hom_ext (map_eq_of_comparison hF hu hH hK hf hg)
    (map_eq_of_comparison hF hl hH hK hf hg) h)) hg.symm)

/-- **Structure functors of nets that respect the factors of tensor products are determined**, with
their symmetric monoidal structures, by the underlying functors. -/
theorem hasTensorOperations_unique {C C' : Dicategory.Operations smc.{1, 0}}
    (hO : HasNetOperations O C) (hC : HasNetTensorCells T C.toCells)
    (h : HasTensorOperations T O C) (hC' : HasNetTensorCells T C'.toCells)
    (h' : HasTensorOperations T O C')
    (hF : HEq C.id₁.toFunctor C'.id₁.toFunctor ∧ HEq C.hcomp.toFunctor C'.hcomp.toFunctor ∧
      HEq C.id₂.toFunctor C'.id₂.toFunctor ∧ HEq C.vcomp.toFunctor C'.vcomp.toFunctor ∧
        HEq C.whiskerR.toFunctor C'.whiskerR.toFunctor ∧
          HEq C.whiskerL.toFunctor C'.whiskerL.toFunctor) :
    HEq C.id₁ C'.id₁ ∧ HEq C.hcomp C'.hcomp ∧ HEq C.id₂ C'.id₂ ∧ HEq C.vcomp C'.vcomp ∧
      HEq C.whiskerR C'.whiskerR ∧ HEq C.whiskerL C'.whiskerL := by
  obtain ⟨⟨C₀, C₁, C₂, s₀, t₀, s₁, t₁, _, _, _, _, _, _⟩, i, his, hit, c, hcs, hct, j, hjs, hjt, v,
    hvs, hvt, r, hrs, hrt, l, hls, hlt, _, _, _, _, _, _⟩ := C
  obtain ⟨⟨C₀', C₁', C₂', s₀', t₀', s₁', t₁', _, _, _, _, _, _⟩, i', his', hit', c', hcs', hct', j',
    hjs', hjt', v', hvs', hvt', r', hrs', hrt', l', hls', hlt', _, _, _, _, _, _⟩ := C'
  obtain ⟨⟨h₀ : C₀ = _, h₁ : C₁ = _, h₂ : C₂ = _⟩, hs₀, ht₀, hs₁, ht₁⟩ := hC.eq
  obtain ⟨⟨h₀' : C₀' = _, h₁' : C₁' = _, h₂' : C₂' = _⟩, hs₀', ht₀', hs₁', ht₁'⟩ := hC'.eq
  subst h₀ h₁ h₂ h₀' h₁' h₂'
  obtain rfl : s₀ = _ := eq_of_heq hs₀
  obtain rfl : t₀ = _ := eq_of_heq ht₀
  obtain rfl : s₁ = _ := eq_of_heq hs₁
  obtain rfl : t₁ = _ := eq_of_heq ht₁
  obtain rfl : s₀' = _ := eq_of_heq hs₀'
  obtain rfl : t₀' = _ := eq_of_heq ht₀'
  obtain rfl : s₁' = _ := eq_of_heq hs₁'
  obtain rfl : t₁' = _ := eq_of_heq ht₁'
  obtain ⟨F₁, F₂, F₃, F₄, F₅, F₆⟩ := hF
  obtain ⟨⟨hsrc, htgt⟩, hupper, hlower⟩ := isStrict_cells T
  have e₁ : i = i' := eq_of_comparison (eq_of_heq F₁) fun A B => by
    have ho (N : FiniteNet) : Hom.obj i N = identityFunctor.obj N :=
      Functor.congr_obj (eq_of_heq hO.id₁) N
    obtain ⟨f, hf, hf'⟩ := h.id₁ A B _ _ .rfl .rfl
    obtain ⟨g, hg, hg'⟩ := h'.id₁ A B _ _ .rfl .rfl
    exact ⟨_, 𝟙 _, inferInstance, heq_comparison_defect (eq_of_heq F₁) (his.trans his'.symm)
      (hit.trans hit'.symm) (ho _) (congrArg₂ (tensor T.defectObj) (ho A) (ho B)) hf hg fun I =>
        (hf' I).hom_eq ((T.product₀ A B).bijective _) ((T.product₁ _ _).bijective I) (hg' I)⟩
  have e₂ : c = c' := eq_of_comparison (eq_of_heq F₂) fun x y => by
    obtain ⟨F, hF, hF'⟩ := hO.hcomp
    have ho {A B N : FiniteNet} (D : Defect A B) (E : Defect B N) :
        Hom.obj c ⟨⟨A, B, D⟩, ⟨B, N, E⟩, rfl⟩ = ⟨A, N, O.comp D E⟩ :=
      (Functor.congr_obj (eq_of_heq hF) _).trans (hF'.map_eq (E := E) (𝟙 (⟨A, B, D⟩ : DefectObj))
        (NetIso.id N.net) (DefectIsoOver.id E.net)).choose_spec.choose
    obtain ⟨⟨A, B, D⟩, ⟨B₁, N, E⟩, hx⟩ := x
    obtain ⟨⟨A', B', D'⟩, ⟨B₁', N', E'⟩, hy⟩ := y
    change B = B₁ at hx
    change B' = B₁' at hy
    subst hx hy
    obtain ⟨e, κ, hκ, hκ'⟩ := exists_isTensorPair htgt hsrc ⟨⟨A, B, D⟩, ⟨B, N, E⟩, rfl⟩
      ⟨⟨A', B', D'⟩, ⟨B', N', E'⟩, rfl⟩
    obtain ⟨f, hf, hf'⟩ := h.hcomp D E D' E' _ _ _ κ .rfl .rfl .rfl .rfl hκ'
    obtain ⟨g, hg, hg'⟩ := h'.hcomp D E D' E' _ _ _ κ .rfl .rfl .rfl .rfl hκ'
    exact ⟨_, κ, hκ, heq_comparison_defect (eq_of_heq F₂) (hcs.trans hcs'.symm)
      (hct.trans hct'.symm) (ho _ _) (congrArg₂ (tensor T.defectObj) (ho D E) (ho D' E')) hf hg
      fun I => (O.fusion _ _).hom_ext (fun a => congrArg (fun φ : NormalStarAlgHom _ _ => φ a)
          ((hf' I).1.hom_eq ((T.product₁ _ _).bijective _) ((T.product₁ _ _).bijective I)
            (hg' I).1)) fun a => congrArg (fun φ : NormalStarAlgHom _ _ => φ a)
          ((hf' I).2.hom_eq ((T.product₁ _ _).bijective _) ((T.product₁ _ _).bijective I)
            (hg' I).2)⟩
  subst e₂
  have e₃ : j = j' := eq_of_comparison (eq_of_heq F₃) fun X Y => by
    obtain ⟨F, hF, hF'⟩ := hO.id₂
    have ho (X : DefectObj) : Hom.obj j X = ⟨_, _, _, _, O.vacuum X.defect⟩ :=
      (Functor.congr_obj (eq_of_heq hF) X).trans (hF'.obj_eq X.defect)
    obtain ⟨f, V, hf, hV, hf'⟩ := h.id₂ X Y _ _ .rfl .rfl
    obtain ⟨g, V', hg, hV', hg'⟩ := h'.id₂ X Y _ _ .rfl .rfl
    obtain rfl := hV.unique hV'
    exact ⟨_, 𝟙 _, inferInstance, heq_comparison_sector (eq_of_heq F₃) (hjs.trans hjs'.symm)
      (hjt.trans hjt'.symm) (ho _) (congrArg₂ (tensor T.sectorObj) (ho X) (ho Y)) hf hg
      (ContinuousLinearMap.ext fun v => (T.space _ _).injective ((hf' v).trans (hg' v).symm))⟩
  have e₄ : v = v' := eq_of_comparison (eq_of_heq F₄) fun x y => by
    obtain ⟨F, hF, hF'⟩ := hO.vcomp
    have ho {A B : FiniteNet} {D E G : Defect A B} (H : DefectSector D E) (K : DefectSector E G) :
        Hom.obj v ⟨⟨A, B, D, E, H⟩, ⟨A, B, E, G, K⟩, rfl⟩ = ⟨A, B, D, G, O.vertical H K⟩ :=
      (Functor.congr_obj (eq_of_heq hF) _).trans (hF'.map_eq (𝟙 (⟨A, B, D, E, H⟩ : SectorObj))
        (𝟙 (⟨A, B, E, G, K⟩ : SectorObj)) rfl).choose_spec.choose
    obtain ⟨⟨A, B, D, E, H⟩, ⟨A₁, B₁, E₁, G, K⟩, hx⟩ := x
    obtain ⟨⟨A', B', D', E', H'⟩, ⟨A₁', B₁', E₁', G', K'⟩, hy⟩ := y
    change (⟨A, B, E⟩ : DefectObj) = ⟨A₁, B₁, E₁⟩ at hx
    change (⟨A', B', E'⟩ : DefectObj) = ⟨A₁', B₁', E₁'⟩ at hy
    cases hx
    cases hy
    obtain ⟨e, κ, hκ, hκ'⟩ := exists_isTensorPair hlower hupper
      ⟨⟨A, B, D, E, H⟩, ⟨A, B, E, G, K⟩, rfl⟩ ⟨⟨A', B', D', E', H'⟩, ⟨A', B', E', G', K'⟩, rfl⟩
    obtain ⟨f, w, hf, hw, hf'⟩ := h.vcomp H K H' K' _ _ _ κ .rfl .rfl .rfl .rfl hκ'
    obtain ⟨g, w', hg, hw', hg'⟩ := h'.vcomp H K H' K' _ _ _ κ .rfl .rfl .rfl .rfl hκ'
    obtain rfl := isTensorStandard_unique ((T.product₁ _ _).bijective standard) hw hw'
    exact ⟨_, κ, hκ, heq_comparison_sector (eq_of_heq F₄) (hvs.trans hvs'.symm)
      (hvt.trans hvt'.symm) (ho _ _) (congrArg₂ (tensor T.sectorObj) (ho H K) (ho H' K')) hf hg
      (hf'.eq (T.isTensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩) hw hg')⟩
  have e₅ : r = r' := eq_of_comparison (eq_of_heq F₅) fun x y => by
    obtain ⟨F, hF, hF'⟩ := hO.whiskerR
    have ho {A B N : FiniteNet} {D E : Defect A B} (H : DefectSector D E) (G : Defect B N) :
        Hom.obj r ⟨⟨A, B, D, E, H⟩, ⟨B, N, G⟩, rfl⟩ = ⟨A, N, _, _, O.whiskerRight H G⟩ :=
      (Functor.congr_obj (eq_of_heq hF) _).trans (hF'.map_eq (E := G)
        (𝟙 (⟨A, B, D, E, H⟩ : SectorObj)) (NetIso.id N.net)
          (DefectIsoOver.id G.net)).choose_spec.choose_spec.choose_spec.choose_spec.choose
    obtain ⟨⟨A, B, D, E, H⟩, ⟨B₁, N, G⟩, hx⟩ := x
    obtain ⟨⟨A', B', D', E', H'⟩, ⟨B₁', N', G'⟩, hy⟩ := y
    change B = B₁ at hx
    change B' = B₁' at hy
    subst hx hy
    obtain ⟨e, κ, hκ, hκ'⟩ := exists_isTensorPair (isStrict_comp hlower htgt) hsrc
      ⟨⟨A, B, D, E, H⟩, ⟨B, N, G⟩, rfl⟩ ⟨⟨A', B', D', E', H'⟩, ⟨B', N', G'⟩, rfl⟩
    obtain ⟨f, w, V, hf, hw, hV, hf'⟩ := h.whiskerR H G H' G' _ _ _ κ .rfl .rfl .rfl .rfl hκ'
    obtain ⟨g, w', V', hg, hw', hV', hg'⟩ :=
      h'.whiskerR H G H' G' _ _ _ κ .rfl .rfl .rfl .rfl hκ'
    obtain rfl := isTensorStandard_unique ((T.product₀ _ _).bijective gluingInterval) hw hw'
    obtain rfl := hV.unique hV'
    exact ⟨_, κ, hκ, heq_comparison_sector (eq_of_heq F₅) (hrs.trans hrs'.symm)
      (hrt.trans hrt'.symm) (ho _ _) (congrArg₂ (tensor T.sectorObj) (ho H G) (ho H' G')) hf hg
      (hf'.eq (T.isTensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩) hw.isTensorSplit hg')⟩
  have e₆ : l = l' := eq_of_comparison (eq_of_heq F₆) fun x y => by
    obtain ⟨F, hF, hF'⟩ := hO.whiskerL
    have ho {A B N : FiniteNet} {E G : Defect B N} (D : Defect A B) (H : DefectSector E G) :
        Hom.obj l ⟨⟨A, B, D⟩, ⟨B, N, E, G, H⟩, rfl⟩ = ⟨A, N, _, _, O.whiskerLeft D H⟩ :=
      (Functor.congr_obj (eq_of_heq hF) _).trans (hF'.map_eq (D := D) (NetIso.id A.net)
        (𝟙 (⟨B, N, E, G, H⟩ : SectorObj))
          (DefectIsoOver.id D.net)).choose_spec.choose_spec.choose_spec.choose_spec.choose
    obtain ⟨⟨A, B, D⟩, ⟨B₁, N, E, G, H⟩, hx⟩ := x
    obtain ⟨⟨A', B', D'⟩, ⟨B₁', N', E', G', H'⟩, hy⟩ := y
    change B = B₁ at hx
    change B' = B₁' at hy
    subst hx hy
    have hi : IsIsofibration (SectorObj.upperFunctor ⋙ DefectObj.srcFunctor) := inferInstance
    obtain ⟨e, κ, hκ, hκ'⟩ := @exists_isTensorPair _ _ _ _ _ hi htgt (isStrict_comp hupper hsrc)
      ⟨⟨A, B, D⟩, ⟨B, N, E, G, H⟩, rfl⟩ ⟨⟨A', B', D'⟩, ⟨B', N', E', G', H'⟩, rfl⟩
    obtain ⟨f, w, V, hf, hw, hV, hf'⟩ := h.whiskerL D H D' H' _ _ _ κ .rfl .rfl .rfl .rfl hκ'
    obtain ⟨g, w', V', hg, hw', hV', hg'⟩ :=
      h'.whiskerL D H D' H' _ _ _ κ .rfl .rfl .rfl .rfl hκ'
    obtain rfl := isTensorStandard_unique ((T.product₀ _ _).bijective gluingInterval) hw hw'
    obtain rfl := hV.unique hV'
    exact ⟨_, κ, hκ, heq_comparison_sector (eq_of_heq F₆) (hls.trans hls'.symm)
      (hlt.trans hlt'.symm) (ho _ _) (congrArg₂ (tensor T.sectorObj) (ho D H) (ho D' H')) hf hg
      (hf'.eq hV.isTensor hw.isTensorSplit hg')⟩
  exact ⟨heq_of_eq e₁, .rfl, heq_of_eq e₃, heq_of_eq e₄, heq_of_eq e₅, heq_of_eq e₆⟩

end FurtherNotions.ConformalNets

end
