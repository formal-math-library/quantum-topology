/-
Morphisms of reduced schemes of finite type over the complex numbers and regular maps.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.SpecPoints

/-!
# Regular maps come from morphisms of schemes

On an open set of a reduced scheme locally of finite type over `ℂ` the regular functions are the
functions on the complex points that are regular at each point.  So a map of complex points that
pulls back regular functions to regular functions comes from a unique morphism.

## Main results

* `FurtherNotions.ComplexVariety.eq_of_evalHom_eq`: regular functions are determined by their values.
* `FurtherNotions.ComplexVariety.exists_eq_evalHom`: functions that are regular at each point.
* `FurtherNotions.ComplexVariety.map_injective`: morphisms are determined by the complex points.
* `FurtherNotions.ComplexVariety.exists_map_eq`: regular maps come from morphisms.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Set
open StatementNotions.SchemePoints
open FurtherTheory.AnalyticPoints (map)

noncomputable section

namespace FurtherNotions.ComplexVariety

variable {S T : Over (Spec (CommRingCat.of ℂ))}

/-- A regular function on an open set of a reduced scheme is determined by its values. -/
theorem eq_of_evalHom_eq [LocallyOfFiniteType S.hom] [IsReduced S.left] {U : S.left.Opens}
    {a b : Γ(S.left, U)} (h : ∀ (p) (hp : p ∈ pointsIn U), evalHom p hp a = evalHom p hp b) :
    a = b := by
  refine sub_eq_zero.1 ((basicOpen_eq_bot_iff _).1 (le_bot_iff.1 (le_of_pointsIn_subset
    fun p hp => ?_)))
  have h1 := (RingedSpace.isUnit_res_basicOpen S.left.toRingedSpace (a - b)).map (evalHom p hp)
  have h2 : evalHom p (pointsIn_mono (S.left.basicOpen_le _) hp) (a - b) = 0 := by
    rw [map_sub, h, sub_self]
  exact absurd h1 ((evalHom_res (S.left.basicOpen_le (a - b)) p hp (a - b)).trans h2 ▸
    not_isUnit_zero)

/-- A function that is regular at the points of an open set is a regular function on it. -/
theorem exists_eq_evalHom [LocallyOfFiniteType S.hom] [IsReduced S.left] {U : S.left.Opens}
    {z : analyticPoints S → ℂ} (hz : ∀ p ∈ pointsIn U, IsSectionAt z p) :
    ∃ a : Γ(S.left, U), ∀ (p) (hp : p ∈ pointsIn U), evalHom p hp a = z p := by
  choose V s hV hs using fun p : pointsIn U => hz p p.2
  obtain ⟨a, ha, -⟩ := S.left.sheaf.existsUnique_gluing' (fun p => U ⊓ V p) U
    (fun p => homOfLE inf_le_left) (le_of_pointsIn_subset fun p hp => by
      rw [pointsIn_iSup]
      exact mem_iUnion.2 ⟨⟨p, hp⟩, (pointsIn_inf _ _).ge ⟨hp, hV _⟩⟩)
    (fun p => S.left.presheaf.map (homOfLE inf_le_right).op (s p)) fun p p' =>
      eq_of_evalHom_eq fun q hq => by
        have h (p : pointsIn U) (hp : q ∈ pointsIn (U ⊓ V p)) : evalHom q hp
            (S.left.presheaf.map (homOfLE inf_le_right).op (s p)) = z q :=
          (evalHom_res inf_le_right q hp (s p)).trans (hs p q _).symm
        exact (evalHom_res inf_le_left q hq _).trans ((h p _).trans
          ((h p' (pointsIn_mono inf_le_right hq)).symm.trans
            (evalHom_res inf_le_right q hq _).symm))
  refine ⟨a, fun p hp => ?_⟩
  have hp' : p ∈ pointsIn (U ⊓ V ⟨p, hp⟩) := (pointsIn_inf _ _).ge ⟨hp, hV _⟩
  exact (evalHom_res inf_le_left p hp' a).symm.trans ((congrArg _ (ha ⟨p, hp⟩)).trans
    ((evalHom_res inf_le_right p hp' _).trans (hs ⟨p, hp⟩ p _).symm))

/-- **Morphisms from a reduced scheme are determined by the complex points.** -/
theorem map_injective [LocallyOfFiniteType S.hom] [IsReduced S.left] [LocallyOfFiniteType T.hom]
    [IsSeparated T.hom] : Function.Injective fun f : S ⟶ T => map f := by
  intro f g hfg
  have h1 : LocallyOfFiniteType (f.left ≫ T.hom) := by
    rw [Over.w]
    infer_instance
  refine Over.OverMorphism.ext (ext_of_apply_eq T.hom univ isOpen_univ.isLocallyClosed dense_univ
    (fun x _ hx => ?_) (by rw [Over.w, Over.w]))
  obtain ⟨p, rfl⟩ := exists_basePoint_eq hx
  exact congrArg basePoint (congrFun hfg p)

/-- An open subscheme. -/
abbrev openPart (U : S.left.Opens) : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (U.ι ≫ S.hom)

/-- The inclusion of an open subscheme. -/
abbrev openPartHom (U : S.left.Opens) : openPart U ⟶ S :=
  Over.homMk U.ι

instance (U : S.left.Opens) : IsOpenImmersion (openPartHom U).left :=
  inferInstanceAs (IsOpenImmersion U.ι)

theorem range_map_openPartHom (U : S.left.Opens) : range (map (openPartHom U)) = pointsIn U := by
  rw [FurtherTheory.AnalyticPoints.range_map_eq_pointsIn]
  exact congrArg pointsIn U.opensRange_ι

/-- The pull back of regular functions between open sets. -/
theorem exists_pullback [LocallyOfFiniteType S.hom] [IsReduced S.left] {U : S.left.Opens}
    {V : T.left.Opens} {ε : analyticPoints S → analyticPoints T}
    (hε : ∀ p ∈ pointsIn U, ∀ z, IsSectionAt z (ε p) → IsSectionAt (z ∘ ε) p)
    (hUV : ∀ p ∈ pointsIn U, ε p ∈ pointsIn V) :
    ∃ φ : Γ(T.left, V) →+* Γ(S.left, U), ∀ (p) (hp : p ∈ pointsIn U),
      (evalHom p hp).comp φ = evalHom (ε p) (hUV p hp) := by
  classical
  have key (b : Γ(T.left, V)) : ∃ a : Γ(S.left, U), ∀ (p) (hp : p ∈ pointsIn U),
      evalHom p hp a = evalHom (ε p) (hUV p hp) b := by
    let z (q : analyticPoints T) : ℂ := if hq : q ∈ pointsIn V then evalHom q hq b else 0
    obtain ⟨a, ha⟩ := exists_eq_evalHom (z := z ∘ ε) fun p hp =>
      hε p hp z ⟨V, b, hUV p hp, fun q hq => dif_pos hq⟩
    exact ⟨a, fun p hp => (ha p hp).trans (dif_pos (hUV p hp))⟩
  choose φ hφ using key
  refine ⟨{ toFun := φ, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    fun p hp => RingHom.ext fun b => hφ b p hp⟩
  all_goals
    intros
    refine eq_of_evalHom_eq fun p hp => ?_
    simp only [hφ, map_one, map_mul, map_zero, map_add]

/-- A regular map between the points of affine opens comes from a morphism. -/
theorem exists_map_eq_of_affine [LocallyOfFiniteType S.hom] [IsReduced S.left] {U : S.left.Opens}
    (hU : IsAffineOpen U) {V : T.left.Opens} (hV : IsAffineOpen V)
    {ε : analyticPoints S → analyticPoints T}
    (hε : ∀ p ∈ pointsIn U, ∀ z, IsSectionAt z (ε p) → IsSectionAt (z ∘ ε) p)
    (hUV : ∀ p ∈ pointsIn U, ε p ∈ pointsIn V) :
    ∃ g : openPart U ⟶ T, ∀ q, map g q = ε (map (openPartHom U) q) := by
  obtain ⟨φ, hφ⟩ := exists_pullback hε hUV
  have hφC : φ.comp (constHom V) = constHom U := RingHom.ext fun c =>
    eq_of_evalHom_eq fun p hp => by
      rw [← RingHom.comp_apply, ← RingHom.comp_assoc, hφ, evalHom_comp_constHom,
        ← RingHom.comp_apply, evalHom_comp_constHom]
  refine ⟨Over.homMk (hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hV.fromSpec) ?_,
    fun q => toHom_injective ?_⟩
  · show (hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hV.fromSpec) ≫ T.hom = U.ι ≫ S.hom
    rw [Category.assoc, Category.assoc, fromSpec_comp_hom, ← Spec.map_comp,
      ← hU.isoSpec_hom_fromSpec, Category.assoc, fromSpec_comp_hom, ← hφC]
    rfl
  · have hp : map (openPartHom U) q ∈ pointsIn U := mem_pointsIn_iff.2 (basePoint q).2
    have h1 : toHom q ≫ hU.isoSpec.hom =
        Spec.map (CommRingCat.ofHom (evalHom (map (openPartHom U) q) hp)) := by
      rw [← cancel_mono hU.fromSpec, eq_specMap_evalHom, Category.assoc, hU.isoSpec_hom_fromSpec]
      rfl
    show toHom q ≫ hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hV.fromSpec = _
    rw [reassoc_of% h1, ← Spec.map_comp_assoc, ← eq_specMap_evalHom hV _ (hUV _ hp), ← hφ _ hp]
    rfl

/-- **Regular maps come from morphisms.** -/
theorem exists_map_eq [LocallyOfFiniteType S.hom] [IsReduced S.left] [LocallyOfFiniteType T.hom]
    [IsSeparated T.hom] {ε : analyticPoints S → analyticPoints T}
    (hε : ∀ p z, IsSectionAt z (ε p) → IsSectionAt (z ∘ ε) p) : ∃ g : S ⟶ T, map g = ε := by
  have h (p : analyticPoints S) : ∃ (U : S.left.Opens) (g : openPart U ⟶ T), p ∈ pointsIn U ∧
      ∀ q, map g q = ε (map (openPartHom U) q) := by
    obtain ⟨V, hV, hpV, -⟩ := exists_isAffineOpen_mem_and_subset
      (X := T.left) (x := basePoint (ε p)) (U := ⊤) trivial
    obtain ⟨U', s', hpU', hs'⟩ := hε p ((pointsIn V).indicator 1)
      ⟨V, 1, mem_pointsIn_iff.2 hpV, fun q hq => by rw [indicator_of_mem hq, map_one]; rfl⟩
    obtain ⟨U, hU, hpU, hUU'⟩ := exists_isAffineOpen_mem_and_subset (mem_pointsIn_iff.1 hpU')
    let s : Γ(S.left, U) := S.left.presheaf.map (homOfLE hUU').op s'
    have hs (q) (hq : q ∈ pointsIn U) : q ∈ pointsIn (S.left.basicOpen s) ↔ ε q ∈ pointsIn V := by
      rw [mem_pointsIn_basicOpen hU s q hq, show evalHom q hq s = _ from evalHom_res hUU' q hq s',
        ← hs']
      simp
    obtain ⟨g, hg⟩ := exists_map_eq_of_affine (hU.basicOpen s) hV (ε := ε) (fun p _ => hε p)
      fun q hq => (hs q (pointsIn_mono (S.left.basicOpen_le s) hq)).1 hq
    exact ⟨_, g, (hs p (mem_pointsIn_iff.2 hpU)).2 (mem_pointsIn_iff.2 hpV), hg⟩
  choose U g hU hg using h
  have hc : TopologicalSpace.IsOpenCover U := top_unique (le_of_pointsIn_subset fun p _ => by
    rw [pointsIn_iSup]
    exact mem_iUnion.2 ⟨p, hU p⟩)
  have hw (p) : (g p).left ≫ T.hom = (U p).ι ≫ S.hom := Over.w (g p)
  have hf (p q) : pullback.fst (U p).ι (U q).ι ≫ (g p).left =
      pullback.snd (U p).ι (U q).ι ≫ (g q).left := by
    let P : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk ((pullback.fst (U p).ι (U q).ι ≫ (U p).ι) ≫ S.hom)
    have : IsReduced P.left :=
      isReduced_of_isOpenImmersion (pullback.fst (U p).ι (U q).ι ≫ (U p).ι)
    have : LocallyOfFiniteType P.hom :=
      inferInstanceAs (LocallyOfFiniteType ((pullback.fst (U p).ι (U q).ι ≫ (U p).ι) ≫ S.hom))
    let a : P ⟶ T := Over.homMk (pullback.fst (U p).ι (U q).ι ≫ (g p).left) (by
      rw [Category.assoc, hw, ← Category.assoc]
      rfl)
    let b : P ⟶ T := Over.homMk (pullback.snd (U p).ι (U q).ι ≫ (g q).left) (by
      rw [Category.assoc, hw, ← Category.assoc, ← pullback.condition]
      rfl)
    refine congrArg (·.left) (map_injective (funext fun r => ?_) : a = b)
    let a' : P ⟶ openPart (U p) :=
      Over.homMk (pullback.fst (U p).ι (U q).ι) (Category.assoc _ _ _).symm
    let b' : P ⟶ openPart (U q) := Over.homMk (pullback.snd (U p).ι (U q).ι) (by
      show _ ≫ (U q).ι ≫ S.hom = _
      rw [← Category.assoc, ← pullback.condition]
      rfl)
    have h1 : map (openPartHom (U p)) (map a' r) = map (openPartHom (U q)) (map b' r) := by
      refine toHom_injective ?_
      show (toHom r ≫ pullback.fst _ _) ≫ (U p).ι = (toHom r ≫ pullback.snd _ _) ≫ (U q).ι
      rw [Category.assoc, pullback.condition, Category.assoc]
    refine (toHom_injective (Category.assoc _ _ _).symm : map a r = map (g p) (map a' r)).trans ?_
    rw [hg, h1, ← hg]
    exact toHom_injective (Category.assoc _ _ _)
  let G : S.left ⟶ T.left :=
    (S.left.openCoverOfIsOpenCover U hc).glueMorphisms (fun p => (g p).left) hf
  have hG (p) : (U p).ι ≫ G = (g p).left :=
    (S.left.openCoverOfIsOpenCover U hc).ι_glueMorphisms (fun p => (g p).left) hf p
  refine ⟨Over.homMk G ((S.left.openCoverOfIsOpenCover U hc).hom_ext _ _ fun p => ?_),
    funext fun p => ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.hom) (hG p)).trans (hw p))
  · obtain ⟨q, hq⟩ := (range_map_openPartHom (U p)).ge (hU p)
    rw [← hq, ← hg]
    refine toHom_injective ?_
    show (toHom q ≫ (U p).ι) ≫ G = toHom q ≫ (g p).left
    rw [Category.assoc, hG]

end FurtherNotions.ComplexVariety
