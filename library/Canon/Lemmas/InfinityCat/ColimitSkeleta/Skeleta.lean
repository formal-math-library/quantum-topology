import Canon.Lemmas.InfinityCat.ColimitSkeleta.Gluing
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Colimits of diagrams of bounded dimension

In a quasicategory with colimits of small discrete diagrams and pushouts, every small diagram of
bounded dimension has a colimit: attaching cells of one dimension glues the colimit of a
skeleton, the colimit of the family of last vertices of the cells and the colimit of their
boundaries (Lurie, *Higher topos theory*, proof of Proposition 4.4.3.2).

## Main results

* `InfinityCat.small_sigma`: small coproducts of small simplicial sets are small.
* `InfinityCat.exists_isStronglyInitial_sigma_stdSimplex`: families of simplices.
* `InfinityCat.exists_isStronglyInitial_of_hasDimensionLT`: diagrams of bounded dimension.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open altSlice

/-- A small coproduct of small simplicial sets is small. -/
theorem small_sigma {J : Type v} [Small.{w} J] [Small.{u} J] (X : J → SSet.{u})
    [∀ j n, Small.{w} ((X j).obj n)] (n : SimplexCategoryᵒᵖ) : Small.{w} ((∐ X).obj n) :=
  small_of_surjective (f := fun a : Σ j, (X j).obj n => (Sigma.ι X a.1).app n a.2) fun y =>
    have ⟨j, x, h⟩ := Cofan.inj_jointly_surjective_of_isColimit
      (isColimitCofanMkObjOfIsColimit ((evaluation _ _).obj n) _ _ (coproductIsCoproduct X)) y
    ⟨⟨j, x⟩, h⟩

/-- A subcomplex of a small simplicial set is small. -/
instance small_subcomplex {K : SSet.{u}} [∀ n, Small.{w} (K.obj n)] (A : K.Subcomplex)
    (n : SimplexCategoryᵒᵖ) : Small.{w} ((A : SSet.{u}).obj n) :=
  small_of_injective (f := fun x => x.1) Subtype.val_injective

/-- A standard simplex is small. -/
instance small_stdSimplex (d : ℕ) (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((Δ[d] : SSet.{u}).obj n) :=
  small_of_injective stdSimplex.objEquiv.injective

/-- The skeleta of a simplicial set have bounded dimension. -/
theorem hasDimensionLT_skeletonOfMono_bot (K : SSet.{u}) (n : ℕ) :
    HasDimensionLT (skeletonOfMono (Subcomplex.ι (⊥ : K.Subcomplex)) n : SSet.{u}) n :=
  ⟨fun m hm => by
    ext y
    refine ⟨fun _ => trivial, fun _ =>
      ((skeletonOfMono (Subcomplex.ι (⊥ : K.Subcomplex)) n).mem_degenerate_iff y).2 ?_⟩
    obtain ⟨x, hx⟩ := y
    by_contra h
    rcases (mem_skeletonOfMono_obj_iff_of_nonDegenerate _ ⟨x, h⟩ n).1 hx with ⟨y, -⟩ | h'
    · exact y.2
    · omega⟩

variable {C : SSet.{u}} [Quasicategory C]

/-- A family of simplices has a colimit when the family of their last vertices does. -/
theorem exists_isStronglyInitial_sigma_stdSimplex {J : Type u}
    (hJ : ∀ p : (∐ fun _ : J => (Δ[0] : SSet.{u})) ⟶ C,
      ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c)
    (d : ℕ) (p : (∐ fun _ : J => (Δ[d] : SSet.{u})) ⟶ C) :
    ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c := by
  let pt : Δ[d] ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[d] :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have : IsIso pt := ⟨snd _ _, lift_snd _ _,
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [pt])⟩
  let e : (∐ fun _ : J => (Δ[d] : SSet.{u})) ≅ (∐ fun _ : J => (Δ[0] : SSet.{u})) ⊗ Δ[d] :=
    Sigma.mapIso (fun _ : J => asIso pt) ≪≫
      (PreservesCoproduct.iso (tensorRight (Δ[d] : SSet.{u})) fun _ : J => (Δ[0] : SSet.{u})).symm
  have := isIso_restrictTo (p := p) e.inv (rfl : e.inv ≫ p = _)
  refine (exists_isStronglyInitial_iff_of_trivialFibration
    (φ := restrictTo e.inv (rfl : e.inv ≫ p = _)) fun _ _ _ _ => inferInstance).2 ?_
  exact (exists_isStronglyInitial_iff_of_trivialFibration
    (trivialFibrations_restrict_lastVertices _ d (e.inv ≫ p))).2 (hJ _)

/-- In a quasicategory with colimits of small discrete diagrams and pushouts, every small diagram
of bounded dimension has a colimit. -/
theorem exists_isStronglyInitial_of_hasDimensionLT
    (hcoprod : ∀ (J : Type u) [Small.{w} J] (p : (∐ fun _ : J => (Δ[0] : SSet.{u})) ⟶ C),
      ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c)
    (hpush : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ C,
      ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c)
    (n : ℕ) : ∀ (K : SSet.{u}) [∀ m, Small.{w} (K.obj m)] [K.HasDimensionLT n] (p : K ⟶ C),
      ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c := by
  induction n with
  | zero =>
    intro K _ _ p
    have : IsEmpty (K _⦋0⦌) :=
      ⟨fun x => (Nat.not_lt_zero _) (K.dim_lt_of_nonDegenerate ⟨x, by simp⟩ 0)⟩
    have hK : ∀ m, IsEmpty (K.obj m) := fun m =>
      ⟨fun x => isEmptyElim (K.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x)⟩
    -- the empty diagram is the family of no vertices
    let e : (∐ fun _ : PEmpty.{u + 1} => (Δ[0] : SSet.{u})) ⟶ K := Sigma.desc fun j => j.elim
    have : IsIso e := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro m
      rw [isIso_iff_bijective]
      refine ⟨fun a => ?_, fun y => (hK m).elim y⟩
      exact (hK m).elim (e.app m a)
    have := isIso_restrictTo (p := p) e (rfl : e ≫ p = _)
    exact (exists_isStronglyInitial_iff_of_trivialFibration
      (φ := restrictTo e (rfl : e ≫ p = _)) fun _ _ _ _ => inferInstance).2 (hcoprod _ _)
  | succ n ih =>
    intro K _ _ p
    let i : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K := Subcomplex.ι _
    let sk : ℕ →o K.Subcomplex := skeletonOfMono i
    have htop : sk (n + 1) = ⊤ :=
      (Subcomplex.eq_top_iff_of_hasDimensionLT _ (n + 1)).2 fun m hm x _ =>
        (congrArg (x ∈ ·) (skeletonOfMono_obj_eq_top i hm)).mpr trivial
    have := hasDimensionLT_skeletonOfMono_bot K n
    let J := relativeCellComplexOfMono.Cell i n
    have : Small.{w} J := small_of_injective (f := fun c : J => c.simplex)
      fun c c' h => relativeCellComplexOfMono.Cell.ext h
    have : ∀ m, Small.{w} ((relativeCellComplexOfMono.sigmaBoundary i n).obj m) := small_sigma _
    have : (relativeCellComplexOfMono.sigmaBoundary i n).HasDimensionLT n :=
      hasDimensionLT_of_isColimit (coproductIsCoproduct _) fun _ => by dsimp; infer_instance
    let top := (sk (n + 1)).ι
    have : IsIso top := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro m
      rw [isIso_iff_bijective]
      refine ⟨Subtype.val_injective, fun x => ⟨⟨x, ?_⟩, rfl⟩⟩
      rw [htop]
      trivial
    have := isIso_restrictTo (p := p) top (rfl : top ≫ p = _)
    refine (exists_isStronglyInitial_iff_of_trivialFibration
      (φ := restrictTo top (rfl : top ≫ p = _)) fun _ _ _ _ => inferInstance).2 ?_
    have sq := relativeCellComplexOfMono.isPushout i n
    have : Mono (relativeCellComplexOfMono.l i n) :=
      MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u})
        (relativeCellComplexOfMono.isPullback i n) (.infer_property _)
    obtain ⟨a, ha⟩ := ih _ (relativeCellComplexOfMono.r i n ≫ top ≫ p)
    obtain ⟨d, hd⟩ := exists_isStronglyInitial_sigma_stdSimplex (hcoprod J) n
      (relativeCellComplexOfMono.b i n ≫ top ≫ p)
    obtain ⟨b, hb⟩ := ih _ (relativeCellComplexOfMono.t i n ≫
      relativeCellComplexOfMono.r i n ≫ top ≫ p)
    have hBD : relativeCellComplexOfMono.l i n ≫ relativeCellComplexOfMono.b i n ≫ top ≫ p =
        relativeCellComplexOfMono.t i n ≫ relativeCellComplexOfMono.r i n ≫ top ≫ p :=
      (sq.w_assoc _).symm
    exact exists_isStronglyInitial_of_isPullback hpush (leftFibrations_forget _)
      (leftFibrations_forget _) (leftFibrations_forget _) (restrictTo_forget _ _)
      (restrictTo_forget _ _) (leftFibrations_restrictTo _ hBD) ha hb hd
      (isPullback_restrictTo sq (p := top ≫ p) rfl rfl rfl hBD)

end InfinityCat
