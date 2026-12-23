/-
Homotopies of maps of realisations that move the base point along an edge.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.PointedMaps
import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyLifting

/-!
# Homotopies that move the base point along an edge

Let a homotopy from the realisation of a simplicial map into a Kan complex move the point of a
vertex `b` along the characteristic map of an edge `e`.

* `FurtherNotions.exists_simplicial_homotopy`: up to a homotopy that fixes the point of `b` it is the
  realisation of a simplicial homotopy with the edge `e` over `b`.
* `FurtherNotions.exists_homotopy_along`: every edge from the image of `b` is such an edge `e`.
* `FurtherNotions.exists_homotopy_toTop`: the realisation of a simplicial homotopy moves the point of
  `b` along the edge over `b`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set SSet

open SSet.modelCategoryQuillen

namespace FurtherNotions

variable {B X : SSet.{u}}

/-- The coordinate along the interval of a point of a simplex of the cylinder. -/
theorem cylinderHomeomorph_fst_simplexMap {n : ℕ} (z : (B ⊗ Δ[1] : SSet.{u}) _⦋n⦌)
    (t : _root_.stdSimplex ℝ (Fin (n + 1))) :
    (cylinderHomeomorph B (simplexMap z t)).1 =
      stdSimplexHomeomorphUnitInterval
        (_root_.stdSimplex.map (SSet.stdSimplex.objEquiv z.2) t) :=
  (congrArg (fun p => stdSimplexHomeomorphUnitInterval (SimplexCategory.toTopHomeo ⦋1⦌ p))
    (congrArg Prod.snd (prodHomeomorph_apply B 1 (simplexMap z t)))).trans
      (congrArg stdSimplexHomeomorphUnitInterval
        ((congrArg _ (toTop_map_simplexMap (snd B Δ[1]) z t)).trans (toTopHomeo_simplexMap z.2 t)))

/-- The points of the simplices degenerate at a vertex are the point of that vertex. -/
theorem simplexMap_of_mem_ofSimplex {b : B _⦋0⦌} {n : ℕ} {σ : B _⦋n⦌}
    (h : σ ∈ (Subcomplex.ofSimplex b).obj (op ⦋n⦌)) (t : _root_.stdSimplex ℝ (Fin (n + 1))) :
    simplexMap σ t = realizationPoint b := by
  obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff b σ).1 h
  rw [simplexMap_map, realizationPoint_eq_simplexMap]
  exact congrArg _ (Subsingleton.elim _ _)

/-- The edge of the cylinder over a vertex. -/
def verticalEdge (b : B _⦋0⦌) : (B ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
  (B.σ 0 b, SSet.stdSimplex.objEquiv.symm (𝟙 _))

theorem cylinderHomeomorph_symm_verticalEdge (b : B _⦋0⦌) (t : unitInterval) :
    (cylinderHomeomorph B).symm (t, realizationPoint b) =
      simplexMap (verticalEdge b) (stdSimplexHomeomorphUnitInterval.symm t) := by
  rw [Homeomorph.symm_apply_eq]
  refine Prod.ext ?_ ?_
  · rw [cylinderHomeomorph_fst_simplexMap]
    change t = stdSimplexHomeomorphUnitInterval (_root_.stdSimplex.map id _)
    simp
  · refine Eq.trans ?_ ((cylinderHomeomorph_snd _).trans (toTop_map_simplexMap _ _ _)).symm
    exact (simplexMap_of_mem_ofSimplex (b := b)
      ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩) _).symm

/-- **Simplicial approximation of a homotopy along an edge.**  A homotopy from the realisation of a
simplicial map that moves the point of `b` along the edge `e` ends, up to a homotopy fixing the
point of `b`, where a simplicial homotopy with the edge `e` over `b` ends. -/
theorem exists_simplicial_homotopy [KanComplex X] (φ : B ⟶ X) (b : B _⦋0⦌) (e : X _⦋1⦌)
    {f : C(SSet.toTop.obj B, SSet.toTop.obj X)} (H : (SSet.toTop.map φ).hom.Homotopy f)
    (hH : ∀ t, H (t, realizationPoint b) =
      simplexMap e (stdSimplexHomeomorphUnitInterval.symm t)) :
    ∃ K : B ⊗ Δ[1] ⟶ X, ι₀ ≫ K = φ ∧ K.app (op ⦋1⦌) (verticalEdge b) = e ∧
      f.HomotopicRel (SSet.toTop.map (ι₁ ≫ K)).hom {realizationPoint b} := by
  let c := cylinderHomeomorph B
  let F : C(SSet.toTop.obj (B ⊗ Δ[1] : SSet.{u}), SSet.toTop.obj X) :=
    ⟨fun z => H (c z), H.continuous.comp c.continuous⟩
  let A : B.Subcomplex := Subcomplex.ofSimplex b
  let Z : (Δ[1] : SSet.{u}).Subcomplex :=
    Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
  let D : (B ⊗ Δ[1] : SSet.{u}).Subcomplex := A.unionProd Z
  -- the map is simplicial on the bottom and over `b`
  have h₀ : ∀ n (z : (B ⊗ Δ[1] : SSet.{u}) _⦋n⦌), z.2 ∈ Z.obj (op ⦋n⦌) → ∀ t,
      F (simplexMap z t) = simplexMap (φ.app _ z.1) t := by
    intro n z hz t
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hz
    have h := cylinderHomeomorph_simplexMap z 0 (fun k => by rw [← hf]; rfl) t
    exact (congrArg H h).trans ((H.apply_zero _).trans (toTop_map_simplexMap φ z.1 t))
  have hA : ∀ n (z : (B ⊗ Δ[1] : SSet.{u}) _⦋n⦌), z.1 ∈ A.obj (op ⦋n⦌) → ∀ t,
      F (simplexMap z t) = simplexMap (X.map (stdSimplex.objEquiv z.2).op e) t := by
    intro n z hz t
    have h₂ : (c (simplexMap z t)).2 = realizationPoint b :=
      ((cylinderHomeomorph_snd _).trans (toTop_map_simplexMap _ z t)).trans
        (simplexMap_of_mem_ofSimplex hz t)
    rw [simplexMap_map]
    have h : c (simplexMap z t) = (_, realizationPoint b) :=
      Prod.ext (cylinderHomeomorph_fst_simplexMap z t) h₂
    refine (congrArg H h).trans ?_
    rw [hH, Homeomorph.symm_apply_apply]
  obtain ⟨g, hg⟩ := exists_hom_of_isSimplicialAt (F.comp (SSet.toTop.map D.ι).hom) fun n σ => by
    have hσ : F.comp (SSet.toTop.map D.ι).hom ∘ simplexMap σ = F ∘ simplexMap σ.1 :=
      funext fun t => congrArg F (toTop_map_simplexMap D.ι σ t)
    rcases (Subcomplex.mem_unionProd_iff A Z σ.1).1 σ.2 with h | h
    · exact ⟨_, fun t => (congrFun hσ t).trans (h₀ n σ.1 h t)⟩
    · exact ⟨_, fun t => (congrFun hσ t).trans (hA n σ.1 h t)⟩
  obtain ⟨K, hK, ⟨R⟩⟩ := exists_hom_homotopicRel D g F fun a => (DFunLike.congr_fun hg a).symm
  have hKF : ∀ n (z : (B ⊗ Δ[1] : SSet.{u}) _⦋n⦌), z ∈ D.obj (op ⦋n⦌) → ∀ t,
      simplexMap (K.app _ z) t = F (simplexMap z t) := by
    intro n z hz t
    refine ((congrArg (fun k => simplexMap (k.app _ (⟨z, hz⟩ : D.toSSet _⦋n⦌)) t) hK).trans
      ((toTop_map_simplexMap g _ t).symm.trans (DFunLike.congr_fun hg _))).trans
        (congrArg F (toTop_map_simplexMap D.ι (⟨z, hz⟩ : D.toSSet _⦋n⦌) t))
  refine ⟨K, ?_, ?_, ?_⟩
  · refine NatTrans.ext (funext fun m => ?_)
    obtain ⟨⟨m⟩⟩ := m
    refine ConcreteCategory.hom_ext _ _ fun σ =>
      simplexMap_injective (ContinuousMap.ext fun t => ?_)
    have h : (ι₀.app (op ⦋m⦌) σ : (B ⊗ Δ[1] : SSet.{u}) _⦋m⦌).2 ∈ Z.obj (op ⦋m⦌) :=
      (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, rfl⟩
    exact (hKF m (ι₀.app _ σ) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)) t).trans
      (h₀ m _ h t)
  · have h : (verticalEdge b).1 ∈ A.obj (op ⦋1⦌) :=
      (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩
    refine simplexMap_injective (ContinuousMap.ext fun t => ?_)
    refine (hKF 1 (verticalEdge b) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)) t).trans
      ((hA 1 _ h t).trans ?_)
    change simplexMap (X.map (𝟙 (op ⦋1⦌)) e) t = _
    simp
  · have hc : ∀ x, c.symm (1, x) = SSet.toTop.map ι₁ x := fun x => by
      obtain ⟨n, σ, t, rfl⟩ := exists_simplexMap_eq x
      rw [toTop_map_simplexMap, Homeomorph.symm_apply_eq]
      exact (cylinderHomeomorph_simplexMap (ι₁.app _ σ) 1 (fun _ => rfl) t).symm
    have hF : ∀ x, F (SSet.toTop.map ι₁ x) = f x := fun x => by
      rw [← hc]
      exact (congrArg H (c.apply_symm_apply (1, x))).trans (H.apply_one x)
    refine ⟨{ toFun := fun p => R (p.1, SSet.toTop.map ι₁ p.2)
              continuous_toFun := R.continuous.comp (continuous_fst.prodMk
                ((SSet.toTop.map ι₁).hom.continuous.comp continuous_snd))
              map_zero_left := fun x => ?_
              map_one_left := fun x => ?_
              prop' := fun t x hx => ?_ }⟩
    · rw [R.apply_zero]
      exact hF x
    · rw [R.apply_one, Functor.map_comp]
      rfl
    · obtain rfl := mem_singleton_iff.1 hx
      refine (R.eq_fst t ?_).trans (hF _)
      rw [realizationPoint_eq_simplexMap, toTop_map_simplexMap]
      exact simplexMap_mem_range ((Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inr (Subcomplex.mem_ofSimplex_obj b))) _

/-- A simplicial map into a Kan complex moves along every edge from its value at `b`. -/
theorem exists_homotopy_along [KanComplex X] (φ : B ⟶ X) (b : B _⦋0⦌) (e : X _⦋1⦌)
    (he : X.δ 1 e = φ.app _ b) :
    ∃ K : B ⊗ Δ[1] ⟶ X, ι₀ ≫ K = φ ∧ K.app (op ⦋1⦌) (verticalEdge b) = e := by
  let A : B.Subcomplex := Subcomplex.ofSimplex b
  have hga : ι₀ ≫ snd (A : SSet) Δ[1] ≫ yonedaEquiv.symm e = A.ι ≫ φ := by
    have h : (yonedaEquiv.symm e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = φ.app _ b := by
      refine Eq.trans ?_ he
      exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => X.map f.op e)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))
    rw [show A.ι = const b from Subcomplex.ofSimplex_ι b, const_comp, ← h, ← const_comp,
      ← ι₀_snd, Category.assoc]
  obtain ⟨K, h₀, h₁, -⟩ := exists_lift_homotopy₀ A (p := Limits.terminal.from X) φ
    (snd _ _ ≫ yonedaEquiv.symm e) (Limits.terminal.from _) hga (Limits.terminal.hom_ext _ _)
      (Limits.terminal.hom_ext _ _)
  refine ⟨K, h₀, ?_⟩
  have h : (verticalEdge b).1 ∈ A.obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩
  refine (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋1⦌))
    ((⟨_, h⟩, (verticalEdge b).2) : _ × _)).trans ?_
  exact ConcreteCategory.congr_hom (X.map_id (op ⦋1⦌)) e

/-- The points of the bottom and the top of the cylinder. -/
theorem cylinderHomeomorph_symm_end (i : Fin 2) (x : SSet.toTop.obj B) :
    (cylinderHomeomorph B).symm (if i = 0 then 0 else 1, x) =
      SSet.toTop.map (lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm i))) x := by
  obtain ⟨n, σ, t, rfl⟩ := exists_simplexMap_eq x
  rw [toTop_map_simplexMap, Homeomorph.symm_apply_eq]
  exact (cylinderHomeomorph_simplexMap ((lift (𝟙 B) (const _)).app _ σ) i (fun _ => rfl) t).symm

/-- The realisation of a simplicial homotopy moves the point of a vertex along the edge over it. -/
theorem exists_homotopy_toTop {φ ψ : B ⟶ X} {K : B ⊗ Δ[1] ⟶ X} (h₀ : ι₀ ≫ K = φ)
    (h₁ : ι₁ ≫ K = ψ) (b : B _⦋0⦌) :
    ∃ H : (SSet.toTop.map φ).hom.Homotopy (SSet.toTop.map ψ).hom,
      ∀ t, H (t, realizationPoint b) = simplexMap (K.app (op ⦋1⦌) (verticalEdge b))
        (stdSimplexHomeomorphUnitInterval.symm t) := by
  subst h₀ h₁
  let c := cylinderHomeomorph B
  refine ⟨{ toFun := fun p => SSet.toTop.map K (c.symm p)
            continuous_toFun := (SSet.toTop.map K).hom.continuous.comp c.symm.continuous
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_ }, fun t => ?_⟩
  · refine (congrArg (SSet.toTop.map K) (cylinderHomeomorph_symm_end 0 x)).trans ?_
    rw [Functor.map_comp]
    rfl
  · refine (congrArg (SSet.toTop.map K) (cylinderHomeomorph_symm_end 1 x)).trans ?_
    rw [Functor.map_comp]
    rfl
  · exact (congrArg (SSet.toTop.map K) (cylinderHomeomorph_symm_verticalEdge b t)).trans
      (toTop_map_simplexMap K _ _)

/-- The end of a simplicial homotopy at a vertex is the end of the edge over it. -/
theorem δ_zero_verticalEdge (K : B ⊗ Δ[1] ⟶ X) (b : B _⦋0⦌) :
    X.δ 0 (K.app (op ⦋1⦌) (verticalEdge b)) = (ι₁ ≫ K).app _ b := by
  refine (ConcreteCategory.congr_hom (K.naturality (SimplexCategory.δ 0).op)
    (verticalEdge b)).symm.trans (congrArg (K.app (op ⦋0⦌)) (Prod.ext ?_ ?_))
  · exact ConcreteCategory.congr_hom (B.δ_comp_σ_self (i := 0)) b
  · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))

end FurtherNotions

end
