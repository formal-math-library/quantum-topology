import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.FreeLinear.FillSquare
import Canon.Lemmas.InfinityCat.SelfTensored
import Canon.Lemmas.InfinityCat.FreeLinear.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.LocalizationExistence

/-!
# The coCartesian arrows over an edge

For `q : X ⟶ S` and an edge `f : s ⟶ t` of `S`, the coCartesian arrows over `f` form a simplicial
subset of the arrows of `X`.  For a coCartesian fibration they are a trivial fibration over the
fibre at `s` by their sources; when the fibre at `t` is contractible they are one over pairs of a
source and a target.

## Main definitions

* `InfinityCat.arrowsOverEdge q f`, with `arrowsOverEdge.source` and `arrowsOverEdge.target`.

## Main results

* `InfinityCat.arrowsOverEdge.rlp_source`, `InfinityCat.arrowsOverEdge.rlp_ends`.
* `InfinityCat.arrowsOverEdge.exists_section`: an associated functor gives a section.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

open HomInitial (endMap)

variable {X S K : SSet.{u}} (q : X ⟶ S) {s t : S _⦋0⦌} (f : Edge s t)

/-- The coCartesian arrows of `q` over the edge `f`. -/
noncomputable def arrowsOverEdge : ((ihom (Δ[1] : SSet.{u})).obj X).Subcomplex :=
  coCartesianArrows q ⊓
    fibre ((ihom (Δ[1] : SSet.{u})).map q)
      (SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.yonedaEquiv.symm f.edge)))

/-- A map out of the cylinder that is constant along the base, as a constant map into arrows. -/
theorem curry_fst_eq_const {Y : SSet.{u}} (g : Δ[1] ⟶ Y) :
    curry (fst (Δ[1] : SSet.{u}) K ≫ g) =
      SSet.const (SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) Δ[0] ≫ g))) := by
  have h : curry (fst (Δ[1] : SSet.{u}) Δ[0] ≫ g) =
      SSet.const (SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) Δ[0] ≫ g))) :=
    SSet.yonedaEquiv.injective (yonedaEquiv_const _).symm
  conv_lhs => rw [show fst (Δ[1] : SSet.{u}) K ≫ g =
    Δ[1] ◁ stdSimplex.isTerminalObj₀.from K ≫ fst _ _ ≫ g by simp, curry_natural_left, h,
    comp_const]

/-- The constant map of the interval at a vertex is the degenerate edge. -/
theorem yonedaEquiv_const_edge (z : X _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const z : Δ[1] ⟶ X) = X.σ 0 z :=
  congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => X.map φ.op z) (Subsingleton.elim _ _)

namespace arrowsOverEdge

/-- The homotopy of the arrows over an edge lies over that edge. -/
theorem uncurry_comp :
    uncurry (arrowsOverEdge q f).ι ≫ q = fst _ _ ≫ SSet.yonedaEquiv.symm f.edge := by
  have h := congrArg (Subcomplex.homOfLE
    (inf_le_right : arrowsOverEdge q f ≤ fibre ((ihom (Δ[1] : SSet.{u})).map q) _) ≫ ·)
    (fibre_ι_comp ((ihom (Δ[1] : SSet.{u})).map q)
      (SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.yonedaEquiv.symm f.edge))))
  rw [← uncurry_natural_right]
  refine (congrArg uncurry (h.trans (comp_const _ _))).trans ?_
  rw [← curry_fst_eq_const, uncurry_curry]
  rfl

/-- A family of coCartesian arrows over the edge, as a map to `arrowsOverEdge`. -/
noncomputable def mk (l : Δ[1] ⊗ K ⟶ X) (hl : l ≫ q = fst _ _ ≫ SSet.yonedaEquiv.symm f.edge)
    (hc : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l))) :
    K ⟶ (arrowsOverEdge q f : SSet.{u}) :=
  Subcomplex.lift (curry l) (le_inf (range_le_fullSubcomplex _ fun k => by
      change IsCoCartesianEdge q (ihomEdge _)
      rw [ihomEdge_app, uncurry_curry]
      exact hc k) (range_le_fibre _ _ _ (by
      rw [← curry_natural_right, hl, curry_fst_eq_const])))

variable {q f}

/-- The homotopy of the family `mk l`. -/
theorem uncurry_mk (l : Δ[1] ⊗ K ⟶ X) (hl) (hc) :
    uncurry (mk q f l hl hc ≫ (arrowsOverEdge q f).ι) = l := by
  exact (congrArg uncurry (Subcomplex.lift_ι _ _)).trans (uncurry_curry l)

/-- The components of a family of arrows over the edge are coCartesian. -/
theorem isCoCartesianEdge_uncurry (k : K ⟶ (arrowsOverEdge q f : SSet.{u})) (x : K _⦋0⦌) :
    IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ uncurry (k ≫ (arrowsOverEdge q f).ι))) := by
  rw [← ihomEdge_app]
  exact (vertex_mem_fullSubcomplex_iff _).1 (k.app _ x).2.1

variable (q f)

/-- The sources of the arrows over the edge. -/
noncomputable def source : (arrowsOverEdge q f : SSet.{u}) ⟶ (fibre q s : SSet.{u}) :=
  Subcomplex.lift ((arrowsOverEdge q f).ι ≫ arrowEnd X 0) (range_le_fibre _ _ _ (by
    rw [← lift_const_uncurry, Category.assoc, uncurry_comp, lift_fst_assoc, const_comp,
      yonedaEquiv_symm_app_zero, f.src_eq]))

/-- The targets of the arrows over the edge. -/
noncomputable def target : (arrowsOverEdge q f : SSet.{u}) ⟶ (fibre q t : SSet.{u}) :=
  Subcomplex.lift ((arrowsOverEdge q f).ι ≫ arrowEnd X 1) (range_le_fibre _ _ _ (by
    rw [← lift_const_uncurry, Category.assoc, uncurry_comp, lift_fst_assoc, const_comp,
      yonedaEquiv_symm_app_one, f.tgt_eq]))

variable {q f}

/-- The source of a family of arrows is the start of its homotopy. -/
theorem comp_source (k : K ⟶ (arrowsOverEdge q f : SSet.{u})) :
    k ≫ source q f ≫ (fibre q s).ι =
      endMap 0 K ≫ uncurry (k ≫ (arrowsOverEdge q f).ι) := by
  rw [source, Subcomplex.lift_ι, ← Category.assoc, ← lift_const_uncurry]

/-- The target of a family of arrows is the end of its homotopy. -/
theorem comp_target (k : K ⟶ (arrowsOverEdge q f : SSet.{u})) :
    k ≫ target q f ≫ (fibre q t).ι =
      endMap 1 K ≫ uncurry (k ≫ (arrowsOverEdge q f).ι) := by
  rw [target, Subcomplex.lift_ι, ← Category.assoc, ← lift_const_uncurry]

/-- The sources of the coCartesian arrows over an edge form a trivial fibration. -/
theorem rlp_source (hq : IsCoCartesianFibration q) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (source q f) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a x} sq => ?_⟩
  have hx : x ≫ (fibre q s).ι ≫ q = SSet.const s := by rw [fibre_ι_comp, comp_const]
  obtain ⟨l, hl, hla, hl₀, hlc⟩ := hq.exists_transport_of_mono ∂Δ[n].ι (x ≫ (fibre q s).ι)
    (fst _ _ ≫ SSet.yonedaEquiv.symm f.edge) (uncurry (a ≫ (arrowsOverEdge q f).ι))
    (by rw [lift_fst_assoc, const_comp, yonedaEquiv_symm_app_zero, f.src_eq, Category.assoc, hx])
    (by rw [uncurry_natural_left, Category.assoc, uncurry_comp, whiskerLeft_fst_assoc,
      whiskerLeft_fst_assoc])
    ((comp_source a).symm.trans (by rw [← Category.assoc, sq.w, Category.assoc]))
    (isCoCartesianEdge_uncurry a)
  refine ⟨⟨⟨mk q f l hl hlc, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (arrowsOverEdge q f).ι, Category.assoc, ← uncurry_injective.eq_iff,
      uncurry_natural_left, uncurry_mk, hla]
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, comp_source, uncurry_mk]
    exact hl₀

/-- When the fibre over the target is contractible, the coCartesian arrows over an edge are
determined by their ends up to a contractible choice. -/
theorem rlp_ends [Quasicategory S] (hq : IsCoCartesianFibration q)
    (ht : (MorphismProperty.monomorphisms SSet.{u}).rlp (toUnit (fibre q t : SSet.{u}))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (lift (source q f) (target q f)) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq => ?_⟩
  let C : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  let x : Δ[n] ⟶ (fibre q s : SSet.{u}) := b ≫ fst _ _
  let y : Δ[n] ⟶ (fibre q t : SSet.{u}) := b ≫ snd _ _
  have hax : a ≫ source q f = C.ι ≫ x := by simpa [x] using congrArg (· ≫ fst _ _) sq.w
  have hay : a ≫ target q f = C.ι ≫ y := by simpa [y] using congrArg (· ≫ snd _ _) sq.w
  -- arrows with the prescribed sources
  obtain ⟨k₀, hk₀a, hk₀x⟩ := exists_lift_of_rlp_mono (rlp_source hq) C.ι a x hax
  -- a homotopy between the targets, in the contractible fibre
  have he : ∀ i, Subcomplex.lift (endMap i _) (endMap_mem_unionProd C i) ≫ Subcomplex.ι _ =
      endMap i (Δ[n] : SSet.{u}) := fun i => Subcomplex.lift_ι _ _
  obtain ⟨g, hg₀, hg₁, hgC⟩ := HomInitial.exists_glue_ends C (snd _ _ ≫ C.ι ≫ y)
    (k₀ ≫ target q f) y
    (by rw [lift_snd_assoc, Category.id_comp, ← Category.assoc C.ι k₀, hk₀a, hay])
    (by rw [lift_snd_assoc, Category.id_comp])
  obtain ⟨γ, hγ, -⟩ := exists_lift_of_rlp_mono ht (Subcomplex.ι _) g (toUnit _) (toUnit_unique _ _)
  have hγi : ∀ i : Fin 2, endMap i (Δ[n] : SSet.{u}) ≫ γ = ![k₀ ≫ target q f, y] i := fun i => by
    rw [← he, Category.assoc, hγ]
    ext d z
    fin_cases i
    · exact hg₀ d _ rfl
    · exact hg₁ d _ rfl
  have hγC : Δ[1] ◁ C.ι ≫ γ = snd _ _ ≫ C.ι ≫ y := by
    rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, hγ]
    ext d ⟨z, k⟩
    exact hgC d _ k.2
  -- the square
  have := hq.1
  have hgi : ∀ i : Fin 2, ![snd _ _ ≫ x ≫ (fibre q s).ι, γ ≫ (fibre q t).ι] i ≫ q =
      SSet.const (Y := S) ((SSet.yonedaEquiv.symm f.edge).app _ (stdSimplex.obj₀Equiv.symm i)) := by
    intro i
    fin_cases i
    · exact ((Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (x ≫ ·) (fibre_ι_comp q s))))).trans
        ((congrArg (snd _ _ ≫ ·) (comp_const _ _)).trans ((comp_const _ _).trans
          (congrArg SSet.const ((yonedaEquiv_symm_app_zero f.edge).trans f.src_eq).symm)))
    · exact ((Category.assoc _ _ _).trans (congrArg (γ ≫ ·) (fibre_ι_comp q t))).trans
        ((comp_const _ _).trans
          (congrArg SSet.const ((yonedaEquiv_symm_app_one f.edge).trans f.tgt_eq).symm))
  have hdeg : ∀ k : (Δ[n] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge q (SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (SSet.const k) ≫ snd _ _ ≫ x ≫ (fibre q s).ι)) := fun k => by
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr
      (isCoCartesianEdge_σ hq.1 (((fibre q s).ι).app _ (x.app _ k)))
    rw [lift_snd_assoc, const_comp]
    exact yonedaEquiv_const_edge _
  obtain ⟨l, hlv, hlw, hlg, hlC⟩ := exists_fill_square (r := q) C
    (snd _ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm f.edge) (uncurry (k₀ ≫ (arrowsOverEdge q f).ι))
    ![snd _ _ ≫ x ≫ (fibre q s).ι, γ ≫ (fibre q t).ι]
    (snd _ _ ≫ uncurry (a ≫ (arrowsOverEdge q f).ι))
    (by rw [uncurry_natural_left, Category.assoc, uncurry_comp, whiskerLeft_fst_assoc,
      lift_snd_assoc, Category.id_comp])
    (fun i => by rw [hgi, whiskerLeft_snd_assoc, lift_fst_assoc, const_comp, comp_const])
    (fun i => by
      fin_cases i
      · change endMap 0 _ ≫ snd _ _ ≫ x ≫ _ = _
        rw [lift_snd_assoc, Category.id_comp, ← hk₀x, Category.assoc, comp_source]
        rfl
      · change endMap 0 _ ≫ γ ≫ _ = _
        rw [← Category.assoc, hγi]
        exact (Category.assoc _ _ _).trans (comp_target k₀))
    (by rw [uncurry_natural_left, Category.assoc, Category.assoc, uncurry_comp,
      whiskerLeft_fst_assoc, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc])
    (by rw [lift_snd_assoc, Category.id_comp, ← hk₀a, Category.assoc, uncurry_natural_left])
    (fun i => by
      rw [whiskerLeft_snd_assoc]
      fin_cases i
      · change snd _ _ ≫ endMap 0 _ ≫ _ = Δ[1] ◁ C.ι ≫ snd _ _ ≫ x ≫ _
        rw [← comp_source, ← Category.assoc a, hax, Category.assoc, whiskerLeft_snd_assoc]
      · change snd _ _ ≫ endMap 1 _ ≫ _ = Δ[1] ◁ C.ι ≫ γ ≫ _
        rw [← comp_target, ← Category.assoc a, hay, ← Category.assoc _ γ, hγC, Category.assoc,
          Category.assoc]
        simp only [Category.assoc, y])
    hdeg
  have : Quasicategory (𝟙_ SSet.{u}) :=
    ⟨fun _ _ σ₀ _ _ => ⟨toUnit _, toUnit_unique _ _⟩⟩
  have hc : ∀ k, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ endMap 1 _ ≫ l)) := fun k =>
    isCoCartesianEdge_fourth_side hq.1 l k (by rw [hlw]; exact isCoCartesianEdge_uncurry _ k)
      (fun i => by
        rw [hlg]
        fin_cases i
        · exact hdeg k
        · refine isCoCartesianEdge_of_isInvertibleEdge hq.1
            (Edge.mk' (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ γ ≫ (fibre q t).ι))) ?_
          refine (congrArg (SSet.IsInvertibleEdge _) ?_).mpr
            (LocalizationExistence.isInvertibleEdge_app (fibre q t).ι (isInvertibleEdge_of_rlp ht
              (e := SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ γ))
              (y := PUnit.unit) rfl))
          exact SSet.yonedaEquiv_comp _ _)
  refine ⟨⟨⟨mk q f (endMap 1 _ ≫ l) ?_ hc, ?_, ?_⟩⟩⟩
  · rw [Category.assoc, hlv, lift_snd_assoc, Category.id_comp]
  · rw [← cancel_mono (arrowsOverEdge q f).ι, Category.assoc, ← uncurry_injective.eq_iff,
      uncurry_natural_left, uncurry_mk, ← Category.assoc, ← endMap_comp, Category.assoc, hlC,
      lift_snd_assoc, Category.id_comp]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ← cancel_mono (fibre q s).ι, Category.assoc, comp_source,
        uncurry_mk]
      have h := congrArg (endMap 1 _ ≫ ·) (hlg 0)
      change endMap 1 _ ≫ Δ[1] ◁ endMap 0 _ ≫ l = endMap 1 _ ≫ snd _ _ ≫ x ≫ _ at h
      rw [lift_snd_assoc, Category.id_comp, ← Category.assoc, endMap_comp, Category.assoc] at h
      exact h
    · rw [Category.assoc, lift_snd, ← cancel_mono (fibre q t).ι, Category.assoc, comp_target,
        uncurry_mk]
      have h := congrArg (endMap 1 _ ≫ ·) (hlg 1)
      change endMap 1 _ ≫ Δ[1] ◁ endMap 1 _ ≫ l = endMap 1 _ ≫ γ ≫ _ at h
      rw [← Category.assoc, endMap_comp, Category.assoc, ← Category.assoc _ γ, hγi] at h
      exact h

/-- An associated functor gives a section of the sources, with that functor as targets. -/
theorem exists_section {F : (fibre q s : SSet.{u}) ⟶ fibre q t}
    (hF : IsAssociatedFunctor q f F) :
    ∃ σ : (fibre q s : SSet.{u}) ⟶ arrowsOverEdge q f,
      σ ≫ source q f = 𝟙 _ ∧ σ ≫ target q f = F := by
  obtain ⟨h, ⟨hh, hc⟩, h₀, h₁⟩ := hF
  refine ⟨mk q f (lift (snd _ _) (fst _ _) ≫ h) ?_ fun k => ?_, ?_, ?_⟩
  · rw [Category.assoc, hh, lift_snd_assoc]
  · rw [comp_lift_assoc, lift_snd, lift_fst]
    exact hc k
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, comp_source, uncurry_mk, Category.id_comp,
      comp_lift_assoc, lift_snd, lift_fst]
    exact h₀
  · rw [← cancel_mono (fibre q t).ι, Category.assoc, comp_target, uncurry_mk, comp_lift_assoc,
      lift_snd, lift_fst]
    exact h₁

end arrowsOverEdge

end InfinityCat
