import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LocalCommas

/-!
# Gluing families of local objects over simplices

A map to the comma category over `σ : L ⟶ K` is the same as a compatible family of maps to those
over the simplices of `L`: the triples of `L` are covered by those of its simplices.

## Main results

* `InfinityCat.LocalComma.exists_glue`, `InfinityCat.LocalComma.hom_ext_simplices`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

open MarkedPair

namespace MarkedPair

variable {X S C K A : SSet.{u}} {q : X ⟶ S}

/-- The family of a map to sections over a map. -/
abbrev overFamily {v : K ⟶ S} (a : A ⟶ sectionsOver q v) : K ⊗ A ⟶ X :=
  K ◁ a ≫ sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)

/-- The family lies over the map. -/
theorem overFamily_comp {v : K ⟶ S} (a : A ⟶ sectionsOver q v) :
    overFamily a ≫ q = fst _ _ ≫ v :=
  ((whiskerLeft_sectionFamily_spec a).1).trans (congrArg (_ ≫ ·) (baseAt_fst v))

/-- The family has coCartesian edges along the base. -/
theorem isCoCartesianEdge_overFamily {v : K ⟶ S} (a : A ⟶ sectionsOver q v) (e : K _⦋1⦌)
    (y : A _⦋0⦌) : IsCoCartesianEdge q ((overFamily a).app _ (e, A.σ 0 y)) :=
  (whiskerLeft_sectionFamily_spec a).2 e y

/-- A family over a map with coCartesian edges along the base gives a map to the sections. -/
theorem exists_overFamily_eq {v : K ⟶ S} (l : K ⊗ A ⟶ X) (hl : l ≫ q = fst _ _ ≫ v)
    (he : ∀ (e : K _⦋1⦌) (y : A _⦋0⦌), IsCoCartesianEdge q (l.app _ (e, A.σ 0 y))) :
    ∃ a : A ⟶ sectionsOver q v, overFamily a = l :=
  exists_hom_sectionsAt l (by rw [baseAt_fst, hl]) he

/-- Maps to sections over a map are determined by their families. -/
theorem overFamily_injective {v : K ⟶ S} {a a' : A ⟶ sectionsOver q v}
    (h : overFamily a = overFamily a') : a = a' :=
  sectionsAt_hom_ext h

/-- The family of a restriction. -/
theorem overFamily_restriction {u : C ⟶ S} {v : K ⟶ S} (a : A ⟶ sectionsOver q v) (r : C ⟶ K)
    (h : r ≫ v = u) : overFamily (a ≫ restriction q r h) = r ▷ A ≫ overFamily a :=
  whiskerLeft_restrict_sectionFamily (restriction_family r h) a

end MarkedPair

namespace LocalComma

variable {X S K Z Z' L A : SSet.{u}} {q : X ⟶ S}

section Lift

variable (σ : L ⟶ K) (w : Z' ⟶ K) {n : ℕ}

/-- A triple, read in the triples of its point. -/
def pointLift (y : (arrowTriples σ w) _⦋n⦌) :
    Δ[n] ⟶ arrowTriples ((SSet.yonedaEquiv.symm ((triplePoint σ w).app _ y)) ≫ σ) w :=
  triplesLift _ w (𝟙 _) ((SSet.yonedaEquiv.symm y) ≫ tripleArrow σ w)
    ((SSet.yonedaEquiv.symm y) ≫ tripleEnd σ w)
    (by
      rw [Category.id_comp, Category.assoc, ← triplePoint_comp, ← SSet.yonedaEquiv_symm_comp,
        Category.assoc])
    (by rw [Category.assoc, tripleArrow_comp, Category.assoc])

/-- A triple read in the triples of its point gives the triple. -/
theorem pointLift_map (y : (arrowTriples σ w) _⦋n⦌) :
    pointLift σ w y ≫ arrowTriplesMap (SSet.yonedaEquiv.symm ((triplePoint σ w).app _ y)) rfl w =
      (SSet.yonedaEquiv.symm y) := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, arrowTriplesMap_point, pointLift, ← Category.assoc, triplesLift_point,
      Category.id_comp, SSet.yonedaEquiv_symm_comp]
  · rw [Category.assoc, arrowTriplesMap_arrow, pointLift, triplesLift_arrow]
  · rw [Category.assoc, arrowTriplesMap_end, pointLift, triplesLift_end]

end Lift

variable {σ : L ⟶ K} {w : Z' ⟶ K} {u : Z' ⟶ S}

/-- The value of a family over the simplices at a triple. -/
def evalTriple
    (f : ∀ (n : ℕ) (x : L _⦋n⦌), A ⟶ sectionsOver q
      (tripleEnd ((SSet.yonedaEquiv.symm x) ≫ σ) w ≫ u))
    (m : ℕ) (y : (arrowTriples σ w) _⦋m⦌) (α : A _⦋m⦌) : X _⦋m⦌ :=
  SSet.yonedaEquiv (lift (pointLift σ w y) (SSet.yonedaEquiv.symm α) ≫
    overFamily (v := tripleEnd ((SSet.yonedaEquiv.symm ((triplePoint σ w).app _ y)) ≫ σ) w ≫ u)
      (f m _))

/-- A compatible family evaluates a triple of a simplex in any of its faces. -/
theorem evalAt
    (f : ∀ (n : ℕ) (x : L _⦋n⦌), A ⟶ sectionsOver q
      (tripleEnd ((SSet.yonedaEquiv.symm x) ≫ σ) w ≫ u))
    (hf : ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : L _⦋n⦌) (h : SSet.stdSimplex.map θ ≫
      (SSet.yonedaEquiv.symm x) ≫ σ =
        (SSet.yonedaEquiv.symm (L.map θ.op x)) ≫ σ), f n x ≫ restriction q
          (arrowTriplesMap (SSet.stdSimplex.map θ) h w)
          (by rw [← Category.assoc, arrowTriplesMap_end]) = f m (L.map θ.op x))
    (n m : ℕ) (x : L _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (p : L _⦋m⦌) (hp : L.map θ.op x = p)
    (g : Δ[m] ⟶ arrowTriples ((SSet.yonedaEquiv.symm p) ≫ σ) w)
      (y : (arrowTriples ((SSet.yonedaEquiv.symm x) ≫ σ) w) _⦋m⦌) (α : A _⦋m⦌)
    (hg : ∀ h, g ≫ arrowTriplesMap (SSet.stdSimplex.map θ) h w = (SSet.yonedaEquiv.symm y)) :
    SSet.yonedaEquiv (lift g (SSet.yonedaEquiv.symm α) ≫ overFamily (f m p)) =
      (overFamily (f n x)).app _ (y, α) := by
  subst hp
  have h : SSet.stdSimplex.map θ ≫ (SSet.yonedaEquiv.symm x) ≫ σ =
    (SSet.yonedaEquiv.symm (L.map θ.op x)) ≫ σ := by
    rw [← Category.assoc, SSet.yonedaEquiv_symm_naturality_left]
  rw [← hf m n θ x h, overFamily_restriction, lift_whiskerRight_assoc, hg h,
    SSet.yonedaEquiv_comp]
  exact congrArg _ (Prod.ext (SSet.yonedaEquiv.apply_symm_apply y)
    (SSet.yonedaEquiv.apply_symm_apply α))

/-- A triple of a simplex is evaluated in the family of that simplex. -/
theorem evalTriple_map
    (f : ∀ (n : ℕ) (x : L _⦋n⦌), A ⟶ sectionsOver q
      (tripleEnd ((SSet.yonedaEquiv.symm x) ≫ σ) w ≫ u))
    (hf : ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : L _⦋n⦌) (h : SSet.stdSimplex.map θ ≫
      (SSet.yonedaEquiv.symm x) ≫ σ =
        (SSet.yonedaEquiv.symm (L.map θ.op x)) ≫ σ), f n x ≫ restriction q
          (arrowTriplesMap (SSet.stdSimplex.map θ) h w)
          (by rw [← Category.assoc, arrowTriplesMap_end]) = f m (L.map θ.op x))
    (n m : ℕ) (x : L _⦋n⦌) (y : (arrowTriples ((SSet.yonedaEquiv.symm x) ≫ σ) w) _⦋m⦌)
    (α : A _⦋m⦌) :
    evalTriple f m ((arrowTriplesMap (SSet.yonedaEquiv.symm x) rfl w).app _ y) α =
      (overFamily (f n x)).app _ (y, α) := by
  have hy : (SSet.yonedaEquiv.symm ((arrowTriplesMap (SSet.yonedaEquiv.symm x) rfl w).app _ y)) =
    (SSet.yonedaEquiv.symm y) ≫ arrowTriplesMap (SSet.yonedaEquiv.symm x) rfl w :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  refine evalAt f hf n m x (stdSimplex.objEquiv ((triplePoint ((SSet.yonedaEquiv.symm x) ≫ σ) w).app
    _ y)) _ ?_ _ y α
    fun h => triples_ext ?_ ?_ ?_
  · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (arrowTriplesMap_point (SSet.yonedaEquiv.symm x) rfl w) _) y).trans rfl).symm
  · rw [Category.assoc, arrowTriplesMap_point, pointLift, ← Category.assoc, triplesLift_point,
      Category.id_comp, SSet.yonedaEquiv_symm_comp y]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_map, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  · rw [Category.assoc, arrowTriplesMap_arrow, pointLift, triplesLift_arrow, hy, Category.assoc,
      arrowTriplesMap_arrow]
  · rw [Category.assoc, arrowTriplesMap_end, pointLift, triplesLift_end, hy, Category.assoc,
      arrowTriplesMap_end]

/-- The values of a compatible family are natural. -/
theorem evalTriple_naturality
    (f : ∀ (n : ℕ) (x : L _⦋n⦌), A ⟶ sectionsOver q
      (tripleEnd ((SSet.yonedaEquiv.symm x) ≫ σ) w ≫ u))
    (hf : ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : L _⦋n⦌) (h : SSet.stdSimplex.map θ ≫
      (SSet.yonedaEquiv.symm x) ≫ σ =
        (SSet.yonedaEquiv.symm (L.map θ.op x)) ≫ σ), f n x ≫ restriction q
          (arrowTriplesMap (SSet.stdSimplex.map θ) h w)
          (by rw [← Category.assoc, arrowTriplesMap_end]) = f m (L.map θ.op x))
    {n m : ℕ} (φ : op ⦋n⦌ ⟶ op ⦋m⦌) (y : (arrowTriples σ w) _⦋n⦌) (α : A _⦋n⦌) :
    evalTriple f m ((arrowTriples σ w).map φ y) (A.map φ α) = X.map φ (evalTriple f n y α) := by
  have hy : (arrowTriplesMap (SSet.yonedaEquiv.symm ((triplePoint σ w).app _ y)) rfl w).app _
      (SSet.yonedaEquiv (pointLift σ w y)) = y := by
    rw [← SSet.yonedaEquiv_comp, pointLift_map, Equiv.apply_symm_apply]
  have e₁ : (arrowTriples σ w).map φ y =
      (arrowTriplesMap (SSet.yonedaEquiv.symm ((triplePoint σ w).app _ y)) rfl w).app _
        ((arrowTriples ((SSet.yonedaEquiv.symm ((triplePoint σ w).app _ y)) ≫ σ) w).map φ
          (SSet.yonedaEquiv (pointLift σ w y))) :=
    (congrArg ((arrowTriples σ w).map φ) hy.symm).trans
      (NatTrans.naturality_apply (arrowTriplesMap (SSet.yonedaEquiv.symm ((triplePoint σ w).app _
        y)) rfl w) φ _).symm
  refine ((congrArg (fun z => evalTriple f m z (A.map φ α)) e₁).trans
    (evalTriple_map f hf n m _ _ _)).trans ?_
  refine Eq.trans ?_ (congrArg (X.map φ) ((evalTriple_map f hf n n _ _ α).symm.trans
    (congrArg (fun z => evalTriple f n z α) hy)))
  have nat : ∀ {P : SSet.{u}} (g : P ⊗ A ⟶ X) (z : P _⦋n⦌) (a : A _⦋n⦌),
      g.app (op ⦋m⦌) (P.map φ z, A.map φ a) = X.map φ (g.app (op ⦋n⦌) (z, a)) :=
    fun {P} g z a =>
      let p : (P ⊗ A) _⦋n⦌ := (z, a)
      NatTrans.naturality_apply g φ p
  exact nat _ _ _

/-- Compatible families of sections over the triples of the simplices glue. -/
theorem exists_glue_sections
    (f : ∀ (n : ℕ) (x : L _⦋n⦌), A ⟶ sectionsOver q
      (tripleEnd ((SSet.yonedaEquiv.symm x) ≫ σ) w ≫ u))
    (hf : ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : L _⦋n⦌) (h : SSet.stdSimplex.map θ ≫
      (SSet.yonedaEquiv.symm x) ≫ σ =
        (SSet.yonedaEquiv.symm (L.map θ.op x)) ≫ σ), f n x ≫ restriction q
          (arrowTriplesMap (SSet.stdSimplex.map θ) h w)
          (by rw [← Category.assoc, arrowTriplesMap_end]) = f m (L.map θ.op x)) :
    ∃ a : A ⟶ sectionsOver q (tripleEnd σ w ≫ u), ∀ (n : ℕ) (x : L _⦋n⦌),
      a ≫ restriction q (arrowTriplesMap (SSet.yonedaEquiv.symm x) rfl w)
        (by rw [← Category.assoc, arrowTriplesMap_end]) = f n x := by
  have key := evalTriple_map f hf
  let Φ : arrowTriples σ w ⊗ A ⟶ X :=
    { app := fun Δ => ↾fun p => evalTriple f Δ.unop.len p.1 p.2
      naturality := fun ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ φ => ConcreteCategory.hom_ext _ _ fun p =>
        evalTriple_naturality f hf φ p.1 p.2 }
  have hΦ : ∀ (n : ℕ) (x : L _⦋n⦌),
      arrowTriplesMap (SSet.yonedaEquiv.symm x) rfl w ▷ A ≫ Φ = overFamily (f n x) := fun n x =>
    SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun p => key n Δ.unop.len x p.1 p.2
  have hmem : ∀ (m : ℕ) (y : (arrowTriples σ w) _⦋m⦌),
      ∃ y₀, (arrowTriplesMap (SSet.yonedaEquiv.symm ((triplePoint σ w).app _ y)) rfl w).app _ y₀ = y
        := fun m y =>
    ⟨SSet.yonedaEquiv (pointLift σ w y), by
      rw [← SSet.yonedaEquiv_comp, pointLift_map, Equiv.apply_symm_apply]⟩
  obtain ⟨a, ha⟩ := exists_overFamily_eq (q := q) (v := tripleEnd σ w ≫ u) Φ
    (SSet.hom_ext fun ⟨⟨n⟩⟩ => ConcreteCategory.hom_ext _ _ fun ⟨y, α⟩ => by
      obtain ⟨y₀, hy₀⟩ := hmem n y
      rw [← hy₀]
      refine (congrArg (q.app _) (key _ _ _ y₀ α)).trans ?_
      refine (congrArg (fun g : arrowTriples ((SSet.yonedaEquiv.symm ((triplePoint σ w).app _ y)) ≫
        σ) w ⊗ A ⟶ S =>
        g.app (op ⦋n⦌) (y₀, α)) (overFamily_comp (f n ((triplePoint σ w).app _ y)))).trans ?_
      exact congrArg (u.app _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (arrowTriplesMap_end _ _ _) _) y₀).symm)
    (fun e α => by
      obtain ⟨e₀, he₀⟩ := hmem 1 e
      rw [← he₀]
      exact (congrArg (IsCoCartesianEdge q) (key _ _ _ e₀ _)).mpr
        (isCoCartesianEdge_overFamily _ e₀ α))
  exact ⟨a, fun n x => overFamily_injective (by rw [overFamily_restriction, ha, hΦ])⟩

/-- Maps to the sections over triples are determined on the simplices. -/
theorem sections_hom_ext_simplices {a a' : A ⟶ sectionsOver q (tripleEnd σ w ≫ u)}
    (h : ∀ (n : ℕ) (x : L _⦋n⦌), a ≫ restriction q (arrowTriplesMap (SSet.yonedaEquiv.symm x) rfl w)
        (by rw [← Category.assoc, arrowTriplesMap_end]) =
      a' ≫ restriction q (arrowTriplesMap (SSet.yonedaEquiv.symm x) rfl w)
        (by rw [← Category.assoc, arrowTriplesMap_end])) : a = a' := by
  refine overFamily_injective
    (SSet.hom_ext fun ⟨⟨m⟩⟩ => ConcreteCategory.hom_ext _ _ fun ⟨y, α⟩ => ?_)
  have e := congrArg (overFamily (v := tripleEnd ((SSet.yonedaEquiv.symm ((triplePoint σ w).app _
    y)) ≫ σ) w ≫ u))
    (h _ ((triplePoint σ w).app _ y))
  rw [overFamily_restriction, overFamily_restriction] at e
  have hy : (arrowTriplesMap (SSet.yonedaEquiv.symm ((triplePoint σ w).app _ y)) rfl w).app _
      (SSet.yonedaEquiv (pointLift σ w y)) = y := by
    rw [← SSet.yonedaEquiv_comp, pointLift_map, Equiv.apply_symm_apply]
  rw [← hy]
  exact congrArg (fun g : arrowTriples ((SSet.yonedaEquiv.symm ((triplePoint σ w).app _ y)) ≫ σ) w ⊗
    A ⟶ X =>
    g.app (op ⦋m⦌) (SSet.yonedaEquiv (pointLift σ w y), α)) e

variable {v : K ⟶ S} {z : Z ⟶ K} {d : (sectionsOver q (z ≫ v)) _⦋0⦌}

/-- Maps to a comma category are determined on the simplices. -/
theorem hom_ext_simplices {F F' : A ⟶ comma q v z d σ}
    (h : ∀ (n : ℕ) (x : L _⦋n⦌), F ≫ map q v z d (SSet.yonedaEquiv.symm x) rfl = F' ≫ map q v z d
      (SSet.yonedaEquiv.symm x) rfl) :
    F = F' := by
  refine overObjects.hom_ext (sections_hom_ext_simplices fun n x => ?_)
    (sections_hom_ext_simplices fun n x => ?_)
  · have e := congrArg (· ≫ overObjects.base _ _) (h n x)
    simpa only [map, Category.assoc, overObjects.comp_mapSquare_base] using e
  · have e := congrArg overObjects.homotopy (h n x)
    simpa only [map, overObjects.homotopy_comp_mapSquare] using e

/-- **Compatible families over the simplices glue.** -/
theorem exists_glue (f : ∀ (n : ℕ) (x : L _⦋n⦌), A ⟶ comma q v z d ((SSet.yonedaEquiv.symm x) ≫ σ))
    (hf : ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : L _⦋n⦌)
      (h : SSet.stdSimplex.map θ ≫ (SSet.yonedaEquiv.symm x) ≫ σ =
        (SSet.yonedaEquiv.symm (L.map θ.op x)) ≫ σ),
      f n x ≫ map q v z d (SSet.stdSimplex.map θ) h = f m (L.map θ.op x)) :
    ∃ F : A ⟶ comma q v z d σ, ∀ (n : ℕ) (x : L _⦋n⦌),
      F ≫ map q v z d (SSet.yonedaEquiv.symm x) rfl = f n x := by
  obtain ⟨M, hM⟩ := exists_glue_sections (fun n x => f n x ≫ overObjects.base _ _)
    fun m n θ x h => by
      have e := congrArg (· ≫ overObjects.base _ _) (hf m n θ x h)
      simpa only [map, Category.assoc, overObjects.comp_mapSquare_base] using e
  obtain ⟨H, hH⟩ := exists_glue_sections (fun n x => overObjects.homotopy (f n x))
    fun m n θ x h => by
      have e := congrArg overObjects.homotopy (hf m n θ x h)
      simpa only [map, overObjects.homotopy_comp_mapSquare] using e
  refine ⟨overObjects.mk M H (sections_hom_ext_simplices fun n x => ?_)
    (sections_hom_ext_simplices fun n x => ?_), fun n x => overObjects.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hH, overObjects.ι₀_homotopy, ← hM]
    simp only [Category.assoc]
    refine congrArg (M ≫ ·) ((restriction_comp _ _).trans
      (((restriction_congr _ _ ?_)).trans (restriction_comp _ _).symm))
    exact (toSlice_naturality (SSet.yonedaEquiv.symm x) rfl z).symm
  · rw [Category.assoc, hH, overObjects.ι₁_homotopy, const_comp]
    exact congrArg SSet.const (restriction_app_app _ _ rfl (arrowTriplesMap_end _ _ z) d).symm
  · rw [map, Category.assoc, overObjects.comp_mapSquare_base, ← Category.assoc,
      overObjects.mk_base, hM]
  · rw [map, overObjects.homotopy_comp_mapSquare, overObjects.homotopy_mk, hH]

end LocalComma

end InfinityCat
