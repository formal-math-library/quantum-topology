import Canon.Lemmas.InfinityCat.Filtered.CommaLeft
import Canon.Lemmas.InfinityCat.Filtered.CommaQuasicategory
import Canon.Lemmas.InfinityCat.Filtered.ConeClosure

/-!
# Cofiltered comma objects are closed under filtered colimits

Let `G : (S ⊗ K) ⊗ Δ[1] ⟶ Y` be a family over `S` of cocones on a filtered `K` with apexes
`q : S ⟶ Y`, such that for a vertex `x` of `Y` the arrows from `x` to the stages account up to
weak equivalence for those to the apex, over every vertex of `S`. If at every stage the opposite
of the comma object of `x` is filtered, so is that of `x` and `q`.

## Main results

* `SSet.exists_isPullback_comma_snd`: base change of comma objects over the source.
* `SSet.isCardinalFiltered_comma_op_of_colimit`: the closure.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

variable {Y : SSet.{u}}

/-- Base change of the comma objects of a vertex, over the sources of the maps. -/
theorem exists_isPullback_comma_snd {F F' : SSet.{u}} (x : Y _⦋0⦌) (q : F ⟶ Y) (h : F' ⟶ F)
    {q' : F' ⟶ Y} (hq : h ≫ q = q') :
    ∃ r : comma (const (X := (Δ[0] : SSet.{u})) x) q' ⟶
        comma (const (X := (Δ[0] : SSet.{u})) x) q,
      IsPullback r (comma.toProd _ q' ≫ snd Δ[0] F') (comma.toProd _ q ≫ snd Δ[0] F) h := by
  obtain ⟨r, hr⟩ := exists_isPullback_comma_precomp (const (X := (Δ[0] : SSet.{u})) x) q h hq
  have hiso : ∀ W : SSet.{u}, IsIso (snd (Δ[0] : SSet.{u}) W) := fun W =>
    ⟨lift (stdSimplex.isTerminalObj₀.from W) (𝟙 W),
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
      lift_snd _ _⟩
  have := hiso F
  have := hiso F'
  exact ⟨r, hr.paste_vert (IsPullback.of_vert_isIso ⟨whiskerLeft_snd _ _⟩)⟩

/-- The product with `K` is the base change along the projection. -/
theorem isPullback_fst_whiskerRight {L S : SSet.{u}} (g : L ⟶ S) (K : SSet.{u}) :
    IsPullback (fst L K) (g ▷ K) g (fst S K) where
  w := (whiskerRight_fst _ _).symm
  isLimit' := ⟨PullbackCone.IsLimit.mk _ (fun s => lift s.fst (s.snd ≫ snd _ _))
    (fun s => lift_fst _ _)
    (fun s => by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, s.condition]
      · rw [Category.assoc, whiskerRight_snd, lift_snd])
    (fun s m h₁ h₂ => by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, h₁]
      · rw [lift_snd, ← h₂, Category.assoc, whiskerRight_snd])⟩

/-- The opposite of the comma object under a vertex is filtered at the colimit of a filtered
family if it is so at every stage. -/
theorem isCardinalFiltered_comma_op_of_colimit [Quasicategory Y] {S K : SSet.{u}}
    [Quasicategory S] (x : Y _⦋0⦌) (G : (S ⊗ K) ⊗ Δ[1] ⟶ Y) (q : S ⟶ Y)
    (hq : ι₁ ≫ G = fst S K ≫ q)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hX : ∀ c : S _⦋0⦌, HigherCat.IsWeakEquivalence (pullback.fst
      (comma.toProd (const (X := (Δ[0] : SSet.{u})) x) ((const c : Δ[0] ⟶ S) ▷ K ▷ Δ[1] ≫ G) ≫
        snd _ _) ι₀))
    (hstage : ∀ k : K _⦋0⦌, IsCardinalFiltered.{w} Cardinal.aleph0
      (comma (const (X := (Δ[0] : SSet.{u})) x) (lift (𝟙 S) (const k) ≫ ι₀ ≫ G)).op) :
    IsCardinalFiltered.{w} Cardinal.aleph0 (comma (const (X := (Δ[0] : SSet.{u})) x) q).op := by
  let z := comma.toProd (const (X := (Δ[0] : SSet.{u})) x) G ≫ snd _ _
  let g := comma.toProd (const (X := (Δ[0] : SSet.{u})) x) q ≫ snd _ _
  have hz : leftFibrations z := leftFibrations_comma_const_snd x G
  have hg : leftFibrations g := leftFibrations_comma_const_snd x q
  have := hg.innerFibration
  have := quasicategory_of_innerFibration g
  obtain ⟨r₁, hr₁⟩ := exists_isPullback_comma_snd x G (ι₁ : S ⊗ K ⟶ _) hq
  obtain ⟨r₂, hr₂⟩ := exists_isPullback_comma_snd x q (fst S K) rfl
  let ψ := (isPullback_fst_whiskerRight g K).isoIsPullback _ _ hr₂
  have sq : IsPullback (ψ.hom ≫ r₁) (g ▷ K) z ι₁ := by
    have h : IsPullback ψ.hom (g ▷ K) (comma.toProd (const (X := (Δ[0] : SSet.{u})) x)
        (fst S K ≫ q) ≫ snd _ _) (𝟙 _) := IsPullback.of_horiz_isIso
      ⟨((isPullback_fst_whiskerRight g K).isoIsPullback_hom_snd _ _ hr₂).trans
        (Category.comp_id _).symm⟩
    have h' := h.paste_horiz hr₁
    rwa [Category.id_comp] at h'
  refine isCardinalFiltered_op_of_cones fun N _ v => Eventual.exists_cone_of_stages hz hg sq hK
    (fun c => ?_) (fun k M _ s hs => ?_) N v
  · obtain ⟨r, hr⟩ := exists_isPullback_comma_snd x G ((const c : Δ[0] ⟶ S) ▷ K ▷ Δ[1]) rfl
    let φ := hr.isoPullback
    let ψ' := pullback.map (pullback.snd z ((const c : Δ[0] ⟶ S) ▷ K ▷ Δ[1])) ι₀
      (comma.toProd (const (X := (Δ[0] : SSet.{u})) x)
        ((const c : Δ[0] ⟶ S) ▷ K ▷ Δ[1] ≫ G) ≫ snd _ _) ι₀ φ.inv (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans (hr.isoPullback_inv_snd).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    have : IsIso ψ' := pullback.map_isIso _ _ _ _ _ _ _ _ _
    have h : pullback.fst (pullback.snd z ((const c : Δ[0] ⟶ S) ▷ K ▷ Δ[1])) ι₀ =
        ψ' ≫ pullback.fst _ ι₀ ≫ φ.hom := by
      rw [pullback.lift_fst_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      ((hX c).comp (HigherCat.isWeakEquivalence_of_isIso _))
  · obtain ⟨r, hr⟩ := exists_isPullback_comma_snd x G (lift (𝟙 S) (const k) ≫ ι₀)
      (Category.assoc _ _ _)
    let a : M ⟶ S := s ≫ pullback.snd _ _ ≫ fst S K
    have ha : a ≫ lift (𝟙 S) (const k) = s ≫ pullback.snd _ _ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc]
      · rw [Category.assoc, lift_snd, comp_const, Category.assoc, hs]
    let m := pullback.lift r ((comma.toProd _ _ ≫ snd _ _) ≫ lift (𝟙 S) (const k))
      (hr.w.trans (Category.assoc _ _ _).symm)
    obtain ⟨y, H, hH₀, hH₁⟩ := exists_cone_of_isCardinalFiltered_op (hstage k) M
      (hr.lift (s ≫ pullback.fst _ _) a (by
        rw [Category.assoc, pullback.condition, reassoc_of% ha]))
    refine ⟨m.app _ y, H ≫ m, by rw [← Category.assoc, hH₀, const_comp], ?_⟩
    rw [← Category.assoc, hH₁]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hr.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hr.lift_snd, ha]

end SSet
