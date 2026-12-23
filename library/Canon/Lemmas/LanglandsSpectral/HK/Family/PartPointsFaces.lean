import Canon.InfinityCat.CorrespondenceFamily
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Canon.Lemmas.LanglandsSpectral.HK.Family.ExtendsFixing
import Canon.Lemmas.LanglandsSpectral.HK.Family.LevelParts

/-!
# Maps into a family on correspondences as sections over parts

For a subcomplex `A` of a simplex and a chain `σ` of operators over that simplex, a map from `A`
to the family on correspondences over `σ` is the same as a section over the points of the parts
of `σ` whose levels lie in a simplex of `A`.  So horns of the family are filled as soon as
sections extend from these points to all points over the parts.

## Main definitions and results

* `LanglandsSpectral.levelEdges`: the edges along which the level is constant.
* `LanglandsSpectral.partsOver`: the points over the parts with levels in a simplex of `A`.
* `LanglandsSpectral.exists_section_partsOver`: the section of a map out of `A`.
* `LanglandsSpectral.innerFibration_correspondenceFamily_proj`: the projection is an inner
  fibration when sections extend from the horns.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace LanglandsSpectral

open InfinityCat

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w}) {n m : ℕ}
  (σ : ComposableArrows O n)

/-- The edges of the points over the parts of a chain along which the level is constant. -/
def levelEdges : Set ((partPoints ω σ) _⦋1⦌) :=
  {e | SubOperation.IsLevelEdge
    ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e)}

/-- The part at a vertex of a simplex of the points over the parts. -/
abbrev partAt {d : SimplexCategoryᵒᵖ} (z : (partPoints ω σ).obj d) (k : Fin (d.unop.len + 1)) :
    SubOperation π σ :=
  ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z).obj k

/-- The levels that occur in a simplex of the points over the parts. -/
abbrev levelsOf {d : SimplexCategoryᵒᵖ} (z : (partPoints ω σ).obj d) : Finset (Fin (n + 1)) :=
  levels σ ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z)

/-- All levels of the parts at the vertices lie in a set exactly when the levels that occur do. -/
theorem levelsOf_subset_iff {d : SimplexCategoryᵒᵖ} (z : (partPoints ω σ).obj d)
    (S : Set (Fin (n + 1))) :
    ↑(levelsOf ω σ z) ⊆ S ↔ ∀ k, (partAt ω σ z k).first ∈ S ∧ (partAt ω σ z k).level ∈ S ∧
      (partAt ω σ z k).last ∈ S := by
  simp only [levelsOf, levels, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
    Set.iUnion_subset_iff, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]

/-- The part at a vertex of a face is the part at its image. -/
theorem partAt_map {d d' : SimplexCategoryᵒᵖ} (φ : d ⟶ d') (z : (partPoints ω σ).obj d)
    (k : Fin (d'.unop.len + 1)) :
    partAt ω σ ((partPoints ω σ).map φ z) k = partAt ω σ z (φ.unop.toOrderHom k) := by
  simp only [partAt, NatTrans.naturality_apply]
  rfl

/-- Some level occurs in each simplex. -/
theorem levelsOf_nonempty {d : SimplexCategoryᵒᵖ} (z : (partPoints ω σ).obj d) :
    (levelsOf ω σ z).Nonempty :=
  ⟨(partAt ω σ z 0).first, mem_levels.2 ⟨0, Or.inl rfl⟩⟩

/-- A point over a part of the restricted chain has the image part. -/
theorem partAt_restrict (τ : Fin (m + 1) →o Fin (n + 1)) {d : SimplexCategoryᵒᵖ}
    (a : (partPoints ω (σ.whiskerLeft τ.monotone.functor)).obj d) (k : Fin (d.unop.len + 1)) :
    partAt ω σ ((partPoints.restrict ω σ τ).app d a) k =
      (SubOperation.restrict σ τ).obj (partAt ω (σ.whiskerLeft τ.monotone.functor) a k) := by
  have h : partPoints.restrict ω σ τ ≫ pullback.fst (nerveMap (SubOperation.toOperation σ)) ω =
      pullback.fst _ ω ≫ nerveMap (SubOperation.restrict σ τ) := pullback.lift_fst _ _ _
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h d) a
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h'
  exact congrArg (fun F => F.obj k) h'

/-- The parts of a chain restricted along an injective map are distinct parts of the chain. -/
theorem restrict_obj_injective {τ : Fin (m + 1) →o Fin (n + 1)} (hτ : Function.Injective τ) :
    Function.Injective (SubOperation.restrict (π := π) σ τ).obj := by
  rintro ⟨f, l, la, _, _, r⟩ ⟨f', l', la', _, _, r'⟩ h
  obtain rfl := hτ (congrArg SubOperation.first h :)
  obtain rfl := hτ (congrArg SubOperation.level h :)
  obtain rfl := hτ (congrArg SubOperation.last h :)
  obtain rfl : r = r' := eq_of_heq (congr_arg_heq SubOperation.root h)
  rfl

/-- Restriction of the parts is faithful, as parts form an ordered set. -/
instance faithful_restrict (τ : Fin (m + 1) →o Fin (n + 1)) :
    (SubOperation.restrict (π := π) σ τ).Faithful :=
  ⟨fun _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _⟩

/-- A map of restricted parts comes from a map of parts of the restricted chain. -/
theorem exists_hom_of_restrict {τ : Fin (m + 1) →o Fin (n + 1)} (hτ : Function.Injective τ)
    {x y : SubOperation π (σ.whiskerLeft τ.monotone.functor)}
    (f : (SubOperation.restrict σ τ).obj x ⟶ (SubOperation.restrict σ τ).obj y) :
    Nonempty (x ⟶ y) := by
  have hle : ∀ {a b : Fin (m + 1)}, τ a ≤ τ b → a ≤ b := fun {a b} h =>
    (τ.monotone.strictMono_of_injective hτ).le_iff_le.1 h
  exact ⟨⟨hle f.first_le, hle f.level_le, hle f.last_le, f.map_root⟩⟩

/-- Restriction along an injective map is a monomorphism on the points over the parts. -/
theorem restrict_app_injective {τ : Fin (m + 1) →o Fin (n + 1)} (hτ : Function.Injective τ)
    (d : SimplexCategoryᵒᵖ) : Function.Injective ((partPoints.restrict ω σ τ).app d) := by
  intro a b h
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
  · refine nerveMap_app_injective _ (restrict_obj_injective σ hτ) d ?_
    have e : partPoints.restrict ω σ τ ≫ pullback.fst (nerveMap (SubOperation.toOperation σ)) ω =
        pullback.fst _ ω ≫ nerveMap (SubOperation.restrict σ τ) := pullback.lift_fst _ _ _
    have e' := fun x => ConcreteCategory.congr_hom (NatTrans.congr_app e d) x
    exact (e' a).symm.trans ((congrArg _ h).trans (e' b))
  · have e : partPoints.restrict ω σ τ ≫ pullback.snd (nerveMap (SubOperation.toOperation σ)) ω =
        pullback.snd _ ω := pullback.lift_snd _ _ _
    have e' := fun x => ConcreteCategory.congr_hom (NatTrans.congr_app e d) x
    exact (e' a).symm.trans ((congrArg _ h).trans (e' b))

/-- The levels of a restricted point lie in the image. -/
theorem levelsOf_restrict_subset (τ : Fin (m + 1) →o Fin (n + 1)) {d : SimplexCategoryᵒᵖ}
    (a : (partPoints ω (σ.whiskerLeft τ.monotone.functor)).obj d) :
    ↑(levelsOf ω σ ((partPoints.restrict ω σ τ).app d a)) ⊆ Set.range τ := by
  refine (levelsOf_subset_iff ω σ _ _).2 fun k => ?_
  rw [partAt_restrict]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- A point whose levels lie in the image of an injective map is restricted along it. -/
theorem exists_restrict_eq {τ : Fin (m + 1) →o Fin (n + 1)} (hτ : Function.Injective τ)
    {d : SimplexCategoryᵒᵖ} {z : (partPoints ω σ).obj d}
    (hz : ↑(levelsOf ω σ z) ⊆ Set.range τ) :
    ∃ a, (partPoints.restrict ω σ τ).app d a = z := by
  have hle : ∀ {a b : Fin (m + 1)}, τ a ≤ τ b → a ≤ b := fun {a b} h =>
    (τ.monotone.strictMono_of_injective hτ).le_iff_le.1 h
  have hobj : ∀ k, ∃ y, (SubOperation.restrict σ τ).obj y = partAt ω σ z k := fun k => by
    obtain ⟨⟨f, hf⟩, ⟨l, hl⟩, ⟨la, hla⟩⟩ := (levelsOf_subset_iff ω σ _ _).1 hz k
    generalize partAt ω σ z k = x at hf hl hla
    obtain ⟨xf, xl, xla, h₁, h₂, xr⟩ := x
    subst hf hl hla
    exact ⟨⟨f, l, la, hle h₁, hle h₂, xr⟩, rfl⟩
  choose y hy using hobj
  have hhom : ∀ {k k'} (f : k ⟶ k'), Nonempty (y k ⟶ y k') := fun {k k'} f =>
    exists_hom_of_restrict σ hτ (eqToHom (hy k) ≫
      ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z).map f ≫
        eqToHom (hy k').symm)
  let G : ComposableArrows (SubOperation π (σ.whiskerLeft τ.monotone.functor)) d.unop.len :=
    { obj := y
      map := fun f => (hhom f).some
      map_id := fun _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _
      map_comp := fun _ _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _ }
  have hG : G ⋙ SubOperation.restrict σ τ =
      (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z :=
    CategoryTheory.Functor.ext hy fun _ _ _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  obtain ⟨a, ha₁, ha₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback (nerveMap (SubOperation.toOperation _)) ω) G
    ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app d z) (by
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := nerveMap (SubOperation.toOperation σ)) (g := ω)) d) z
      refine Eq.trans ?_ e
      exact congrArg (fun F => F ⋙ SubOperation.toOperation σ) hG)
  refine ⟨a, app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_⟩
  · have e : partPoints.restrict ω σ τ ≫ pullback.fst (nerveMap (SubOperation.toOperation σ)) ω =
        pullback.fst _ ω ≫ nerveMap (SubOperation.restrict σ τ) := pullback.lift_fst _ _ _
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app e d) a).trans ?_
    exact (congrArg (fun F => F ⋙ SubOperation.restrict σ τ) ha₁).trans hG
  · have e : partPoints.restrict ω σ τ ≫ pullback.snd (nerveMap (SubOperation.toOperation σ)) ω =
        pullback.snd _ ω := pullback.lift_snd _ _ _
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e d) a).trans ha₂

/-- A monotone map with image inside that of another factors through it. -/
theorem exists_factor_of_range_subset {j : ℕ} {ψ : Fin (j + 1) →o Fin (n + 1)}
    (θ : Fin (m + 1) →o Fin (n + 1)) (hψ : Function.Injective ψ)
    (h : Set.range ψ ⊆ Set.range θ) :
    ∃ μ : Fin (j + 1) →o Fin (m + 1), θ.comp μ = ψ := by
  choose μ hμ using fun a => h ⟨a, rfl⟩
  refine ⟨⟨μ, fun a b hab => ?_⟩, OrderHom.ext _ _ (funext hμ)⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · by_contra hc
    have h₁ := θ.monotone (not_le.1 hc).le
    rw [hμ, hμ] at h₁
    exact ((ψ.monotone hab).lt_of_ne fun e => hlt.ne (hψ e)).not_ge h₁

/-- Every nonempty set of levels is the image of an injective monotone map. -/
theorem exists_orderHom_range_eq {S : Finset (Fin (n + 1))} (hS : S.Nonempty) :
    ∃ (j : ℕ) (ψ : Fin (j + 1) →o Fin (n + 1)), Function.Injective ψ ∧ Set.range ψ = ↑S := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hS.card_pos.ne'
  exact ⟨j, (S.orderEmbOfFin hj).toOrderHom, (S.orderEmbOfFin hj).injective,
    S.range_orderEmbOfFin hj⟩

/-- The simplex of a standard simplex given by a monotone map. -/
abbrev simplexOf (θ : Fin (m + 1) →o Fin (n + 1)) : (Δ[n] : SSet.{w}) _⦋m⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.mkHom θ)

/-- The points over the parts of `σ` whose levels lie in a simplex of `A`. -/
def partsOver (A : (Δ[n] : SSet.{w}).Subcomplex) : (partPoints ω σ).Subcomplex where
  obj d := {z | ∃ (m : ℕ) (θ : Fin (m + 1) →o Fin (n + 1)),
    simplexOf θ ∈ A.obj (op ⦋m⦌) ∧ ↑(levelsOf ω σ z) ⊆ Set.range θ}
  map {d d'} φ := by
    rintro z ⟨m, θ, hθ, hz⟩
    refine ⟨m, θ, hθ, (levelsOf_subset_iff ω σ _ _).2 fun k => ?_⟩
    rw [partAt_map]
    exact (levelsOf_subset_iff ω σ _ _).1 hz _

/-- Over a horn these are the points over the parts missing a level other than its vertex. -/
theorem partsOver_horn {σ : ComposableArrows O (n + 1)} (k : Fin (n + 2)) :
    partsOver ω σ Λ[n + 1, k] = (levelsIn σ (hornLevels k)).preimage
      (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω) := by
  ext d z
  constructor
  · rintro ⟨m, θ, hθ, hz⟩
    obtain ⟨j, hj, hjθ⟩ := (mem_horn_iff_notMem_range (simplexOf θ) k).1 hθ
    exact ⟨j, hj, fun h => hjθ (hz h)⟩
  · rintro ⟨j, hj, hjz⟩
    refine ⟨n, (SimplexCategory.δ j).toOrderHom, (horn.face k j hj).2, fun l hl => ?_⟩
    exact Fin.exists_succAbove_eq fun e => hjz (e ▸ Finset.mem_coe.1 hl)

/-- The restriction along a simplex of `A` lands in the parts over `A`. -/
theorem restrict_mem_partsOver {A : (Δ[n] : SSet.{w}).Subcomplex}
    {θ : Fin (m + 1) →o Fin (n + 1)} (hA : simplexOf θ ∈ A.obj (op ⦋m⦌))
    {d : SimplexCategoryᵒᵖ} (a : (partPoints ω (σ.whiskerLeft θ.monotone.functor)).obj d) :
    (partPoints.restrict ω σ θ).app d a ∈ (partsOver ω σ A).obj d :=
  ⟨m, θ, hA, levelsOf_restrict_subset ω σ θ a⟩

/-- A point over `A` is restricted along an injective simplex of `A` onto its levels. -/
theorem exists_restrict_levels {A : (Δ[n] : SSet.{w}).Subcomplex} {d : SimplexCategoryᵒᵖ}
    {z : (partPoints ω σ).obj d} (hz : z ∈ (partsOver ω σ A).obj d) :
    ∃ (j : ℕ) (ψ : Fin (j + 1) →o Fin (n + 1)) (c : _), Function.Injective ψ ∧
      simplexOf ψ ∈ A.obj (op ⦋j⦌) ∧ Set.range ψ = ↑(levelsOf ω σ z) ∧
        (partPoints.restrict ω σ ψ).app d c = z := by
  obtain ⟨m, θ, hθ, hz⟩ := hz
  obtain ⟨j, ψ, hψ, hr⟩ := exists_orderHom_range_eq (levelsOf_nonempty ω σ z)
  obtain ⟨c, hc⟩ := exists_restrict_eq ω σ hψ hr.ge
  obtain ⟨μ, hμ⟩ := exists_factor_of_range_subset θ hψ (hr ▸ hz)
  refine ⟨j, ψ, c, hψ, ?_, hr, hc⟩
  have h := A.map (SimplexCategory.mkHom μ).op hθ
  rw [← hμ]
  exact h

/-- A map to the family over `σ` gives at each simplex a section on the parts of the face. -/
theorem exists_value {A : (Δ[n] : SSet.{w}).Subcomplex}
    {f : (A : SSet.{w}) ⟶ correspondenceFamily ω β p}
    (hf : f ≫ correspondenceFamily.proj ω β p = A.ι ≫ SSet.yonedaEquiv.symm σ)
    (θ : Fin (m + 1) →o Fin (n + 1)) (hA : simplexOf θ ∈ A.obj (op ⦋m⦌)) :
    ∃ s, f.app (op ⦋m⦌) ⟨simplexOf θ, hA⟩ = ⟨σ.whiskerLeft θ.monotone.functor, s⟩ := by
  obtain ⟨σ', s, hx⟩ : ∃ σ' s, f.app (op ⦋m⦌) ⟨simplexOf θ, hA⟩ = ⟨σ', s⟩ :=
    ⟨(f.app (op ⦋m⦌) ⟨simplexOf θ, hA⟩).1, (f.app (op ⦋m⦌) ⟨simplexOf θ, hA⟩).2, rfl⟩
  obtain rfl : σ' = σ.whiskerLeft θ.monotone.functor := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋m⦌)) ⟨simplexOf θ, hA⟩
    exact (congrArg Sigma.fst hx).symm.trans h
  exact ⟨s, hx⟩

/-- The sections of a map to the family are compatible with faces. -/
theorem value_comp {A : (Δ[n] : SSet.{w}).Subcomplex}
    (f : (A : SSet.{w}) ⟶ correspondenceFamily ω β p)
    {θ : Fin (m + 1) →o Fin (n + 1)} {hA : simplexOf θ ∈ A.obj (op ⦋m⦌)}
    {s} (hs : f.app (op ⦋m⦌) ⟨simplexOf θ, hA⟩ = ⟨σ.whiskerLeft θ.monotone.functor, s⟩)
    {j : ℕ} (μ : Fin (j + 1) →o Fin (m + 1)) {hA' : simplexOf (θ.comp μ) ∈ A.obj (op ⦋j⦌)}
    {s'} (hs' : f.app (op ⦋j⦌) ⟨simplexOf (θ.comp μ), hA'⟩ =
      ⟨σ.whiskerLeft (θ.comp μ).monotone.functor, s'⟩) :
    s'.1 = partPoints.restrict ω (σ.whiskerLeft θ.monotone.functor) μ ≫ s.1 := by
  have h := NatTrans.naturality_apply f (SimplexCategory.mkHom μ).op ⟨simplexOf θ, hA⟩
  have h' := hs'.symm.trans (h.trans (congrArg _ hs))
  exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h').2)

/-- **The section of a map out of `A`** on the points over the parts with levels in `A`. -/
theorem exists_section_partsOver {A : (Δ[n] : SSet.{w}).Subcomplex}
    {f : (A : SSet.{w}) ⟶ correspondenceFamily ω β p}
    (hf : f ≫ correspondenceFamily.proj ω β p = A.ι ≫ SSet.yonedaEquiv.symm σ) :
    ∃ k : (partsOver ω σ A : SSet.{w}) ⟶ E,
      k ≫ p = (partsOver ω σ A).ι ≫ partPoints.base ω β σ ∧
      (∀ e : (partsOver ω σ A : SSet.{w}) _⦋1⦌, e.1 ∈ levelEdges ω σ →
        IsCoCartesianEdge p (k.app _ e)) ∧
      ∀ (m : ℕ) (θ : Fin (m + 1) →o Fin (n + 1)) (_ : Function.Injective θ)
        (hA : simplexOf θ ∈ A.obj (op ⦋m⦌)) (s : _)
        (_ : f.app (op ⦋m⦌) ⟨simplexOf θ, hA⟩ = ⟨σ.whiskerLeft θ.monotone.functor, s⟩)
        (d : SimplexCategoryᵒᵖ) (a : (partPoints ω (σ.whiskerLeft θ.monotone.functor)).obj d),
        k.app d ⟨(partPoints.restrict ω σ θ).app d a, restrict_mem_partsOver ω σ hA a⟩ =
          s.1.app d a := by
  let ι := Σ m, {θ : Fin (m + 1) →o Fin (n + 1) //
    Function.Injective θ ∧ simplexOf θ ∈ A.obj (op ⦋m⦌)}
  choose val hval using fun i : ι => exists_value ω β p σ hf i.2.1 i.2.2.2
  let φ := fun i : ι => partPoints.restrict ω σ i.2.1
  have hmono : ∀ i : ι, Mono (φ i) := fun i => by
    rw [NatTrans.mono_iff_mono_app]
    exact fun d => (mono_iff_injective _).2 (restrict_app_injective ω σ i.2.2.1 d)
  let g : ∀ i : ι, (Subcomplex.range (φ i) : SSet.{w}) ⟶ E := fun i =>
    have := hmono i
    inv (Subfunctor.toRange (φ i)) ≫ (val i).1
  have hg : ∀ (i : ι) (d : SimplexCategoryᵒᵖ) (a : _)
      (h : (φ i).app d a ∈ (Subcomplex.range (φ i)).obj d),
      (g i).app d ⟨(φ i).app d a, h⟩ = (val i).1.app d a := fun i d a h => by
    have := hmono i
    have e : Subfunctor.toRange (φ i) ≫ g i = (val i).1 := IsIso.hom_inv_id_assoc _ _
    rw [← e]
    rfl
  -- two simplices of `A` give the same value
  have hcompat : ∀ (i i' : ι) (d : SimplexCategoryᵒᵖ) (a : _) (a' : _),
      (φ i).app d a = (φ i').app d a' → (val i).1.app d a = (val i').1.app d a' := by
    intro i i' d a a' h
    obtain ⟨j, ψ, c, hψ, hψA, hr, hc⟩ := exists_restrict_levels ω σ
      (restrict_mem_partsOver ω σ i.2.2.2 a)
    obtain ⟨s, hs⟩ := exists_value ω β p σ hf ψ hψA
    have key : ∀ (i : ι) (a : _), (φ i).app d a = (partPoints.restrict ω σ ψ).app d c →
        (val i).1.app d a = s.1.app d c := by
      intro i a ha
      have hsub : Set.range ψ ⊆ Set.range i.2.1 := by
        rw [hr, ← hc, ← ha]
        exact levelsOf_restrict_subset ω σ _ a
      obtain ⟨μ, rfl⟩ := exists_factor_of_range_subset i.2.1 hψ hsub
      rw [value_comp ω β p σ f (hval i) μ hs]
      change _ = (val i).1.app d ((partPoints.restrict ω _ μ).app d c)
      refine congrArg _ (restrict_app_injective ω σ i.2.2.1 d ?_)
      refine ha.trans ?_
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (partPoints.restrict_comp ω σ μ i.2.1) d) c
    exact (key i a hc.symm).trans (key i' a' (h.symm.trans hc.symm)).symm
  obtain ⟨k, hk⟩ := exists_desc_iSup (fun i : ι => Subcomplex.range (φ i)) g
    fun i i' d x hi hi' => by
      obtain ⟨a, rfl⟩ := hi
      obtain ⟨a', ha'⟩ := hi'
      refine (hg i d a ⟨a, rfl⟩).trans ((hcompat i i' d a a' ha'.symm).trans
        (((hg i' d a' ⟨a', rfl⟩).symm).trans ?_))
      exact congrArg (fun y => (g i').app d y) (Subtype.ext ha')
  have hle : partsOver ω σ A ≤ ⨆ i : ι, Subcomplex.range (φ i) := by
    intro d z hz
    obtain ⟨j, ψ, c, hψ, hψA, -, hc⟩ := exists_restrict_levels ω σ hz
    exact le_iSup (fun i : ι => Subcomplex.range (φ i)) ⟨j, ψ, hψ, hψA⟩ d ⟨c, hc⟩
  have hk' : ∀ (i : ι) (d : SimplexCategoryᵒᵖ) (a : _)
      (h : (φ i).app d a ∈ (partsOver ω σ A).obj d),
      (Subcomplex.homOfLE hle ≫ k).app d ⟨(φ i).app d a, h⟩ = (val i).1.app d a :=
    fun i d a h => (hk i d _ ⟨a, rfl⟩ _).trans (hg i d a _)
  refine ⟨Subcomplex.homOfLE hle ≫ k, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ => ?_
    obtain ⟨j, ψ, c, hψ, hψA, -, hc⟩ := exists_restrict_levels ω σ hz
    subst hc
    refine (congrArg (p.app d) (hk' ⟨j, ψ, hψ, hψA⟩ d c hz)).trans ?_
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (val ⟨j, ψ, hψ, hψA⟩).2.1 d) c).trans ?_
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (partPoints.restrict_base ω β σ ψ) d) c).symm
  · rintro ⟨z, hz⟩ he
    obtain ⟨j, ψ, c, hψ, hψA, -, hc⟩ := exists_restrict_levels ω σ hz
    subst hc
    refine (congrArg (IsCoCartesianEdge p) (hk' ⟨j, ψ, hψ, hψA⟩ _ c hz)).mpr ?_
    refine (val ⟨j, ψ, hψ, hψA⟩).2.2 c (hψ ?_)
    exact (congrArg SubOperation.level (partAt_restrict ω σ ψ c 0)).symm.trans
      (he.trans (congrArg SubOperation.level (partAt_restrict ω σ ψ c 1)))
  · intro m θ hθ hA s hs d a
    obtain rfl : s = val ⟨m, θ, hθ, hA⟩ :=
      eq_of_heq (Sigma.mk.inj_iff.1 (hs.symm.trans (hval ⟨m, θ, hθ, hA⟩))).2
    exact hk' ⟨m, θ, hθ, hA⟩ d a _

/-- Sections over a chain extend from the points over the parts with levels in `A`. -/
def ExtendsFromParts (A : (Δ[n] : SSet.{w}).Subcomplex) : Prop :=
  ExtendsFixing p (partPoints.base ω β σ) (levelEdges ω σ)
    (SSet.Subcomplex.isInitialBot.to E) (partsOver ω σ A) ⊤

/-- An extendable pair extends a marked map with the prescribed values to everything. -/
theorem ExtendsFixing.exists_extension_of_isFixedOn {X S C : SSet.{w}} {p : X ⟶ S} {v : C ⟶ S}
    {M : Set (C _⦋1⦌)} {P₀ : C.Subcomplex} {d : (P₀ : SSet.{w}) ⟶ X} {P : C.Subcomplex}
    (h : ExtendsFixing p v M d P ⊤) (f : (P : SSet.{w}) ⟶ X) (hf : f ≫ p = P.ι ≫ v)
    (hfM : ∀ e : (P : SSet.{w}) _⦋1⦌, e.1 ∈ M → IsCoCartesianEdge p (f.app _ e))
    (hfd : ∀ Δ (x : C.obj Δ) (h₀ : x ∈ P₀.obj Δ), f.app Δ ⟨x, h.base Δ h₀⟩ = d.app Δ ⟨x, h₀⟩) :
    ∃ F : C ⟶ X, P.ι ≫ F = f ∧ F ≫ p = v ∧ ∀ e ∈ M, IsCoCartesianEdge p (F.app _ e) := by
  let R := MarkedPair.rim P ⊤ (⊥ : (Δ[0] : SSet.{w}).Subcomplex)
  have hR : Subcomplex.range (R.ι ≫ fst C Δ[0]) ≤ P := by
    rintro d _ ⟨x, rfl⟩
    exact (MarkedPair.mem_rim.1 x.2).2.resolve_left fun h => h
  let f' : (R : SSet.{w}) ⟶ X := Subcomplex.lift (R.ι ≫ fst C Δ[0]) hR ≫ f
  obtain ⟨F, hF, hFf⟩ := h.extend Δ[0] ⊥ f'
    ⟨by rw [Category.assoc, hf, Subcomplex.lift_ι_assoc, Category.assoc],
      fun e hM _ => hfM _ hM⟩
    fun _ _ h₀ => hfd _ _ h₀
  let j : C ⟶ (MarkedPair.over Δ[0] (⊤ : C.Subcomplex) : SSet.{w}) :=
    Subcomplex.lift (lift (𝟙 C) (SSet.stdSimplex.isTerminalObj₀.from C))
      fun _ _ _ => Set.mem_univ _
  refine ⟨j ≫ F, ?_, ?_, fun e he => ?_⟩
  · ext d x
    exact hFf d ((lift (𝟙 C) (SSet.stdSimplex.isTerminalObj₀.from C)).app d x.1)
      (MarkedPair.mem_rim.2 ⟨Set.mem_univ _, Or.inr x.2⟩)
  · rw [Category.assoc, hF.comp]
    rfl
  · refine hF.edge (j.app _ e) he ⟨stdSimplex.obj₀Equiv.symm 0, ?_⟩
    exact stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _

/-- An extendable pair extends a marked map on the smaller member to everything. -/
theorem ExtendsFixing.exists_extension {X S C : SSet.{w}} {p : X ⟶ S} {v : C ⟶ S}
    {M : Set (C _⦋1⦌)} {d : ((⊥ : C.Subcomplex) : SSet.{w}) ⟶ X} {P : C.Subcomplex}
    (h : ExtendsFixing p v M d P ⊤) (f : (P : SSet.{w}) ⟶ X) (hf : f ≫ p = P.ι ≫ v)
    (hfM : ∀ e : (P : SSet.{w}) _⦋1⦌, e.1 ∈ M → IsCoCartesianEdge p (f.app _ e)) :
    ∃ F : C ⟶ X, P.ι ≫ F = f ∧ F ≫ p = v ∧ ∀ e ∈ M, IsCoCartesianEdge p (F.app _ e) :=
  h.exists_extension_of_isFixedOn f hf hfM fun _ _ h₀ => h₀.elim

/-- A section extending that of a map out of a horn is a simplex extending the map. -/
theorem horn_ι_comp_eq {σ : ComposableArrows O (n + 1)} {i : Fin (n + 2)}
    {f : (Λ[n + 1, i] : SSet.{w}) ⟶ correspondenceFamily ω β p}
    (hf : f ≫ correspondenceFamily.proj ω β p = Λ[n + 1, i].ι ≫ SSet.yonedaEquiv.symm σ)
    {k : (partsOver ω σ Λ[n + 1, i] : SSet.{w}) ⟶ E}
    (hk : ∀ (m : ℕ) (θ : Fin (m + 1) →o Fin (n + 2)) (_ : Function.Injective θ)
        (hA : simplexOf θ ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{w}).Subcomplex).obj (op ⦋m⦌))
        (s : _) (_ : f.app (op ⦋m⦌) ⟨simplexOf θ, hA⟩ = ⟨σ.whiskerLeft θ.monotone.functor, s⟩)
        (d : SimplexCategoryᵒᵖ) (a : (partPoints ω (σ.whiskerLeft θ.monotone.functor)).obj d),
        k.app d ⟨(partPoints.restrict ω σ θ).app d a, restrict_mem_partsOver ω σ hA a⟩ =
          s.1.app d a)
    (F : {s : partPoints ω σ ⟶ E // IsCorrespondenceSection ω β p σ s})
    (hF : (partsOver ω σ Λ[n + 1, i]).ι ≫ F.1 = k) :
    Λ[n + 1, i].ι ≫ SSet.yonedaEquiv.symm
      (⟨σ, F⟩ : (correspondenceFamily ω β p).obj (op ⦋n + 1⦌)) = f := by
  refine horn.hom_ext _ _ fun j hj => ?_
  let θ : Fin (n + 1) →o Fin (n + 2) := (SimplexCategory.δ j).toOrderHom
  have hA : simplexOf θ ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{w}).Subcomplex).obj (op ⦋n⦌) :=
    (horn.face i j hj).2
  obtain ⟨s, hs⟩ := exists_value ω β p σ hf θ hA
  refine Eq.trans ?_ hs.symm
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  change partPoints.restrict ω σ θ ≫ F.1 = s.1
  ext d a
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF d)
    ⟨_, restrict_mem_partsOver ω σ hA a⟩).trans
      (hk n θ Fin.succAbove_right_injective hA s hs d a)

/-- **The projection of a family on correspondences is an inner fibration** when sections extend
from the parts over inner horns. -/
theorem innerFibration_correspondenceFamily_proj
    (h : ∀ (n : ℕ) (i : Fin (n + 3)), 0 < i → i < Fin.last (n + 2) →
      ∀ σ : ComposableArrows O (n + 2), ExtendsFromParts ω β p σ Λ[n + 2, i]) :
    InnerFibration (correspondenceFamily.proj ω β p) := by
  refine ⟨fun _ _ _ hι => ?_⟩
  obtain ⟨i, h0, hn⟩ := hι
  refine ⟨fun {f τ} sq => ?_⟩
  obtain ⟨σ, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  obtain ⟨k, hkp, hkM, hk⟩ := exists_section_partsOver ω β p σ sq.w
  obtain ⟨F, hF, hFp, hFM⟩ := (h _ i h0 hn σ).exists_extension k hkp hkM
  refine ⟨⟨⟨SSet.yonedaEquiv.symm
    (⟨σ, F, hFp, hFM⟩ : (correspondenceFamily ω β p).obj (op ⦋_⦌)),
    horn_ι_comp_eq ω β p sq.w hk ⟨F, hFp, hFM⟩ hF, SSet.yonedaEquiv.injective ?_⟩⟩⟩
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  refine (congrArg ((correspondenceFamily.proj ω β p).app _)
    (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_
  exact (SSet.yonedaEquiv.apply_symm_apply σ).symm

end LanglandsSpectral
