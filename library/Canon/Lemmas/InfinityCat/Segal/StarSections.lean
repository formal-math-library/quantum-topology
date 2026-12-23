import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianSectionsQuasicategory
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalArrows
import Canon.Lemmas.InfinityCat.Segal.Star

/-!
# CoCartesian sections over a star

For a map `w` of a star into the base of a coCartesian fibration, evaluation of the coCartesian
sections over `w` at the centre is a trivial fibration onto the fibre, and evaluation at the
leaves is an inner fibration that lifts invertible edges.

## Main results

* `InfinityCat.Star.trivialFibrations_evalVertex_centre`
* `InfinityCat.Star.innerFibration_evalLeaves`
* `InfinityCat.Star.exists_lift_invertible`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace Star

variable {n : ℕ} {T X S : SSet.{u}} {p : X ⟶ S} {w : Star.{u} n ⟶ S}

/-- A ray, as an edge. -/
noncomputable def rayEdge (i : Fin n) : Edge (centre.{u} n) (leaf i) :=
  Edge.mk (SSet.yonedaEquiv (ray i))
    (by rw [δ_one_yonedaEquiv]; exact ray_app_zero i)
    (by rw [δ_zero_yonedaEquiv]; exact ray_app_one i)

/-- Every edge of the star is degenerate or a ray. -/
theorem edge_cases (e : (Star.{u} n) _⦋1⦌) :
    (∃ x, e = (Star.{u} n).σ 0 x) ∨ ∃ i, e = (rayEdge i).edge := by
  rcases h : vertexAt e (Fin.last _) with _ | ⟨⟨i⟩⟩
  · refine Or.inl ⟨centre n, (eq_const_of_last e h).trans ?_⟩
    exact const_app_one (centre n) e
  · have he := eq_ray_of_last e h
    rcases h₀ : vertexAt e 0 with _ | j
    · refine Or.inr ⟨i, he.trans ?_⟩
      refine congrArg (fun t => (ray i).app _ t) (stdSimplex.ext _ _ fun k => ?_)
      change Option.elim (vertexAt e k) (0 : Fin 2) (fun _ => 1) = k
      fin_cases k
      · exact congrArg (fun o => Option.elim o (0 : Fin 2) fun _ => 1) h₀
      · exact congrArg (fun o => Option.elim o (0 : Fin 2) fun _ => 1) h
    · refine Or.inl ⟨leaf i, he.trans ?_⟩
      rw [← ray_app_one i, ← σ_naturality_apply]
      refine congrArg (fun t => (ray i).app _ t) (stdSimplex.ext _ _ fun k => ?_)
      change Option.elim (vertexAt e k) (0 : Fin 2) (fun _ => 1) = 1
      fin_cases k
      · exact congrArg (fun o => Option.elim o (0 : Fin 2) fun _ => 1) h₀
      · exact congrArg (fun o => Option.elim o (0 : Fin 2) fun _ => 1) h

/-- The coCartesian sections over a map of the star. -/
noncomputable abbrev sections (p : X ⟶ S) (w : Star.{u} n ⟶ S) : SSet.{u} :=
  (coCartesianSections p (fst (Star.{u} n) Δ[0] ≫ w) : SSet.{u})

/-- The family of a map to the sections. -/
noncomputable abbrev family (a : T ⟶ sections p w) : Star.{u} n ⊗ T ⟶ X :=
  Star.{u} n ◁ a ≫ familiesMap p (fst (Star.{u} n) Δ[0] ≫ w)

/-- The family lies over the map of the star. -/
theorem family_comp (a : T ⟶ sections p w) : family a ≫ p = fst _ _ ≫ w := by
  rw [Category.assoc, familiesMap_comp, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]

/-- The family of a composite. -/
theorem family_precomp {U : SSet.{u}} (j : U ⟶ T) (a : T ⟶ sections p w) :
    family (j ≫ a) = Star.{u} n ◁ j ≫ family a :=
  MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _

/-- Maps to the sections with one family are equal. -/
theorem sections_hom_ext {a b : T ⟶ sections p w} (h : family a = family b) : a = b :=
  coCartesianFamilies_hom_ext
    (by rw [uncurry_eq_familiesMap, uncurry_eq_familiesMap]; exact h)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The homotopy of a map out of the product with the star along a ray. -/
noncomputable abbrev alongRay (φ : Star.{u} n ⊗ T ⟶ X) (i : Fin n) : T ⊗ Δ[1] ⟶ X :=
  lift (snd T Δ[1] ≫ ray i) (fst _ _) ≫ φ

/-- The component of the homotopy along a ray. -/
theorem component_alongRay (φ : Star.{u} n ⊗ T ⟶ X) (i : Fin n) (t : T _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ alongRay φ i) =
      φ.app _ ((rayEdge i).edge, T.σ 0 t) := by
  rw [comp_lift_assoc, lift_snd_assoc, lift_fst, Category.id_comp, SSet.yonedaEquiv_comp]
  exact congrArg (fun z => φ.app _ z) (Prod.ext rfl
    (const_app_one (A := (Δ[1] : SSet.{u})) t (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))))

/-- The components of the family along the rays are coCartesian. -/
theorem isCoCartesianEdge_component_family (a : T ⟶ sections p w) (i : Fin n) (t : T _⦋0⦌) :
    IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ alongRay (family a) i)) := by
  rw [component_alongRay]
  change IsCoCartesianEdge p ((familiesMap p _).app _ ((rayEdge i).edge, a.app _ (T.σ 0 t)))
  rw [σ_naturality_apply]
  exact isCoCartesianEdge_familiesMap _ _

/-- A map out of the product with the star whose components along the rays are coCartesian is
the family of a map to the sections. -/
theorem exists_sections_hom [Quasicategory S] (hp : InnerFibration p) (φ : Star.{u} n ⊗ T ⟶ X)
    (hφ : φ ≫ p = fst _ _ ≫ w)
    (hc : ∀ i t, IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ alongRay φ i))) :
    ∃ a : T ⟶ sections p w, family a = φ := by
  obtain ⟨a, ha, -⟩ := exists_hom_coCartesianFamilies (g := fst (Star.{u} n) Δ[0] ≫ w) φ
    (stdSimplex.isTerminalObj₀.from T) (by rw [hφ, whiskerLeft_fst_assoc]) fun e y => by
      rcases edge_cases e with ⟨x, rfl⟩ | ⟨i, rfl⟩
      · exact (σ_naturality_apply φ 0 ((x, y) : (Star.{u} n ⊗ T) _⦋0⦌)).symm ▸
          isCoCartesianEdge_σ hp _
      · exact component_alongRay φ i y ▸ hc i y
  exact ⟨a, (uncurry_eq_familiesMap a).symm.trans ha⟩

/-- Evaluation of the sections at a vertex of the star. -/
noncomputable def evalVertex (p : X ⟶ S) (w : Star.{u} n ⟶ S) (x : (Star.{u} n) _⦋0⦌) :
    sections p w ⟶ (fibre p (w.app _ x) : SSet.{u}) :=
  Subcomplex.lift (lift (SSet.const x) (𝟙 _) ≫ familiesMap p (fst (Star.{u} n) Δ[0] ≫ w))
    (range_le_fibre p _ _ (by
      rw [Category.assoc, familiesMap_comp, lift_whiskerLeft_assoc, lift_fst_assoc, const_comp]))

/-- The value of a family at a vertex. -/
@[reassoc]
theorem comp_evalVertex_ι (a : T ⟶ sections p w) (x : (Star.{u} n) _⦋0⦌) :
    a ≫ evalVertex p w x ≫ (fibre p _).ι = lift (SSet.const x) (𝟙 T) ≫ family a := by
  rw [evalVertex, Subcomplex.lift_ι, comp_lift_assoc, comp_const, Category.comp_id,
    lift_whiskerLeft_assoc, Category.id_comp]

/-- The start of the homotopy along a ray. -/
theorem ι₀_alongRay (φ : Star.{u} n ⊗ T ⟶ X) (i : Fin n) :
    ι₀ ≫ alongRay φ i = lift (SSet.const (centre n)) (𝟙 T) ≫ φ := by
  rw [comp_lift_assoc, ι₀_fst, ι₀_snd_assoc, const_comp, ray_app_zero]

/-- The end of the homotopy along a ray. -/
theorem ι₁_alongRay (φ : Star.{u} n ⊗ T ⟶ X) (i : Fin n) :
    ι₁ ≫ alongRay φ i = lift (SSet.const (leaf i)) (𝟙 T) ≫ φ := by
  rw [comp_lift_assoc, ι₁_fst, ι₁_snd_assoc, const_comp, ray_app_one]

/-- A map over the map of the star, tested on the centre and the rays. -/
theorem comp_eq_fst_comp {φ : Star.{u} n ⊗ T ⟶ X}
    (h₀ : (lift (SSet.const (centre n)) (𝟙 T) ≫ φ) ≫ p = SSet.const (w.app _ (centre n)))
    (h : ∀ i, alongRay φ i ≫ p = snd _ _ ≫ ray i ≫ w) : φ ≫ p = fst _ _ ≫ w :=
  hom_ext
    (by rw [lift_fst_assoc, const_comp, ← h₀, Category.assoc])
    fun i => by rw [lift_fst_assoc, Category.assoc, ← h i, Category.assoc]

/-- Evaluation at the centre is a trivial fibration. -/
theorem trivialFibrations_evalVertex_centre [Quasicategory S] (hp : IsCoCartesianFibration p) :
    trivialFibrations (evalVertex p w (centre n)) := by
  intro A B j hj
  have : Mono j := hj
  refine ⟨fun {a b} sq => ?_⟩
  let b' := b ≫ (fibre p (w.app _ (centre n))).ι
  have hb : b' ≫ p = SSet.const (w.app _ (centre n)) := by
    rw [Category.assoc, fibre_ι_comp, comp_const]
  have hjb : lift (SSet.const (centre n)) (𝟙 A) ≫ family a = j ≫ b' := by
    rw [← comp_evalVertex_ι, reassoc_of% sq.w]
  choose G hG₁ hG₂ hG₃ hG₄ using fun i : Fin n =>
    hp.exists_coCartesian_homotopy_of_mono j b' (snd _ _ ≫ ray i ≫ w) (alongRay (family a) i)
      (by rw [ι₀_snd_assoc, const_comp, hb, NatTrans.comp_app_apply, ray_app_zero])
      (by rw [Category.assoc, family_comp, lift_fst_assoc, whiskerRight_snd_assoc, Category.assoc])
      (by rw [ι₀_alongRay, hjb])
      (isCoCartesianEdge_component_family a i)
  let φ := desc b' G hG₃
  have hray : ∀ i, alongRay φ i = G i := ray_desc b' G hG₃
  obtain ⟨l, hl⟩ := exists_sections_hom hp.1 φ
    (comp_eq_fst_comp (by rw [centre_desc, hb]) fun i => by rw [hray, hG₁])
    fun i t => (hray i).symm ▸ hG₄ i t
  refine ⟨⟨⟨l, sections_hom_ext ?_, ?_⟩⟩⟩
  · rw [family_precomp, hl]
    refine hom_ext ?_ fun i => ?_
    · rw [lift_whiskerLeft_assoc, hjb, ← centre_desc b' G hG₃, ← Category.assoc j]
      congr 1
    · refine Eq.trans ?_ (hG₂ i)
      rw [← hray]
      simp only [alongRay, ← Category.assoc]
      congr 1
  · rw [← cancel_mono (fibre p _).ι, Category.assoc, comp_evalVertex_ι, hl, centre_desc]

/-- Evaluation at the leaves. -/
noncomputable def evalLeaves (p : X ⟶ S) (w : Star.{u} n ⟶ S) :
    sections p w ⟶ ∏ᶜ fun i => (fibre p (w.app _ (leaf i)) : SSet.{u}) :=
  Pi.lift fun i => evalVertex p w (leaf i)

/-- Evaluation at the leaves is an inner fibration. -/
theorem innerFibration_evalLeaves [Quasicategory S] (hp : InnerFibration p) :
    InnerFibration (evalLeaves p w) := by
  rw [innerFibration_iff]
  rintro _ _ _ ⟨k, h0, hn⟩
  refine ⟨fun {a b} sq => ?_⟩
  let E (i : Fin n) := b ≫ Pi.π (fun i => (fibre p (w.app _ (leaf i)) : SSet.{u})) i ≫
    (fibre p (w.app _ (leaf i))).ι
  obtain ⟨c, hc⟩ := Quasicategory.hornFilling h0 hn (a ≫ evalVertex p w (centre n))
  let c' := c ≫ (fibre p (w.app _ (centre n))).ι
  have hc' : lift (SSet.const (centre n)) (𝟙 _) ≫ family a =
      (Λ[_, k] : (Δ[_] : SSet.{u}).Subcomplex).ι ≫ c' := by
    rw [← comp_evalVertex_ι, reassoc_of% hc]
  have hE : ∀ i, lift (SSet.const (leaf i)) (𝟙 _) ≫ family a =
      (Λ[_, k] : (Δ[_] : SSet.{u}).Subcomplex).ι ≫ E i := fun i => by
    rw [← comp_evalVertex_ι, ← sq.w_assoc, evalLeaves, Pi.lift_π_assoc]
  choose l hl hlA hlp using fun i : Fin n =>
    exists_lift_cylinder_horn p h0 hn ![c', E i]
      (lift (snd _ _) (fst _ _) ≫ alongRay (family a) i) (fst _ _ ≫ ray i ≫ w)
      (fun ε => by
        fin_cases ε
        · rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
          exact (ι₀_alongRay _ i).trans hc'
        · rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
          exact (ι₁_alongRay _ i).trans (hE i))
      (fun ε => by
        fin_cases ε
        · change c' ≫ p = _
          rw [lift_fst_assoc, const_comp, NatTrans.comp_app_apply]
          rw [show (ray i).app _ (stdSimplex.obj₀Equiv.symm ((fun i => i) ⟨0, _⟩)) = centre n from
            ray_app_zero i]
          exact (Category.assoc _ _ _).trans (by rw [fibre_ι_comp, comp_const])
        · change E i ≫ p = _
          rw [lift_fst_assoc, const_comp, NatTrans.comp_app_apply]
          rw [show (ray i).app _ (stdSimplex.obj₀Equiv.symm ((fun i => i) ⟨1, _⟩)) = leaf i from
            ray_app_one i]
          exact (Category.assoc _ _ _).trans (by rw [Category.assoc, fibre_ι_comp, comp_const,
            comp_const]))
      (by rw [Category.assoc, Category.assoc, family_comp, lift_fst_assoc, Category.assoc,
        lift_snd_assoc, whiskerLeft_fst_assoc])
  let G (i : Fin n) := lift (snd _ _) (fst _ _) ≫ l i
  have hG₀ : ∀ i, ι₀ ≫ G i = c' := fun i => by
    rw [← Category.assoc, comp_lift, ι₀_snd, ι₀_fst]
    exact hl i 0
  have hG₁ : ∀ i, ι₁ ≫ G i = E i := fun i => by
    rw [← Category.assoc, comp_lift, ι₁_snd, ι₁_fst]
    exact hl i 1
  have hGA : ∀ i, (Λ[_, k] : (Δ[_] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ G i =
      alongRay (family a) i := fun i => by
    have e : (Λ[_, k] : (Δ[_] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ lift (snd _ _) (fst _ _) =
        lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ (Λ[_, k] : (Δ[_] : SSet.{u}).Subcomplex).ι := by
      ext <;> simp
    rw [reassoc_of% e, hlA, ← Category.assoc]
    refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
    ext <;> simp
  let φ := desc c' G hG₀
  have hray : ∀ i, alongRay φ i = G i := ray_desc c' G hG₀
  have hvert : ∀ y : (Δ[_] : SSet.{u}) _⦋0⦌,
      y ∈ (Λ[_, k] : (Δ[_] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun y => by
    rw [SSet.horn_obj_zero]; trivial
  obtain ⟨m, hm⟩ := exists_sections_hom hp φ
    (comp_eq_fst_comp
      (by rw [centre_desc, Category.assoc, fibre_ι_comp, comp_const])
      fun i => by rw [hray, Category.assoc, hlp, lift_fst_assoc])
    fun i t => by
      have := isCoCartesianEdge_component_family a i ⟨t, hvert t⟩
      rw [← hGA, lift_whiskerRight_assoc] at this
      exact (hray i).symm ▸ this
  refine ⟨⟨⟨m, sections_hom_ext ?_, ?_⟩⟩⟩
  · rw [family_precomp, hm]
    refine hom_ext ?_ fun i => ?_
    · rw [hc', lift_whiskerLeft_assoc, ← centre_desc c' G hG₀,
        ← Category.assoc (Subfunctor.ι _)]
      congr 1
    · refine Eq.trans ?_ (hGA i)
      rw [← hray]
      simp only [alongRay, ← Category.assoc]
      congr 1
  · refine Pi.hom_ext _ _ fun i => ?_
    rw [← cancel_mono (fibre p (w.app _ (leaf i))).ι, evalLeaves, Category.assoc m, Pi.lift_π,
      Category.assoc, comp_evalVertex_ι, hm, ← ι₁_alongRay, hray, hG₁, Category.assoc]

/-- The triangle of the square whose first side is constant. -/
def squareCollapse : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  mapOfPair ⟨fun x => if x.2 = 0 then 0 else if x.1 = 0 then 1 else 2, by decide⟩

/-- Evaluation at the leaves lifts invertible edges. -/
theorem exists_lift_invertible [Quasicategory S] (hp : InnerFibration p) (x : (sections p w) _⦋0⦌)
    (e : (∏ᶜ fun i => (fibre p (w.app _ (leaf i)) : SSet.{u})) _⦋1⦌)
    (he : (∏ᶜ fun i => (fibre p (w.app _ (leaf i)) : SSet.{u})).δ 1 e = (evalLeaves p w).app _ x)
    (hinv : (∏ᶜ fun i => (fibre p (w.app _ (leaf i)) : SSet.{u})).IsInvertibleEdge e) :
    ∃ e' : (sections p w) _⦋1⦌, (sections p w).δ 1 e' = x ∧ (evalLeaves p w).app _ e' = e := by
  have := quasicategory_of_innerFibration p
  let x' : Δ[0] ⟶ sections p w := SSet.yonedaEquiv.symm x
  let c := SSet.yonedaEquiv (lift (SSet.const (centre n)) (𝟙 _) ≫ family x')
  let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let a (i : Fin n) := SSet.yonedaEquiv (lift (SSet.const v₀) (𝟙 Δ[1]) ≫ alongRay (family x') i)
  let b (i : Fin n) : X _⦋1⦌ := (Pi.π (fun i => (fibre p (w.app _ (leaf i)) : SSet.{u})) i ≫
    (fibre p (w.app _ (leaf i))).ι).app _ e
  have hid : (𝟙 (Δ[0] : SSet.{u})) = SSet.const v₀ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have ha₁ : ∀ i, X.δ 1 (a i) = c := fun i => by
    rw [δ_one_component, ι₀_alongRay]
    exact congrArg _ (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  have hab : ∀ i, X.δ 0 (a i) = X.δ 1 (b i) := fun i => by
    rw [δ_zero_component, ι₁_alongRay, ← δ_naturality_apply, he, ← comp_evalVertex_ι,
      ← NatTrans.comp_app_apply, evalLeaves, Pi.lift_π_assoc, NatTrans.comp_app_apply]
    refine congrArg _ ?_
    refine Eq.trans ?_ (yonedaEquiv_symm_app_id x)
    exact congrArg _ (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  have hpa : ∀ i, p.app _ (a i) = w.app _ (rayEdge i).edge := fun i => by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, family_comp, lift_fst_assoc,
      Category.assoc, lift_snd_assoc, Category.id_comp, SSet.yonedaEquiv_comp]
    rfl
  have hpb : ∀ i, p.app _ (b i) = S.σ 0 (w.app _ (leaf i)) := fun i => by
    rw [← NatTrans.comp_app_apply, Category.assoc, fibre_ι_comp, NatTrans.comp_app_apply]
    exact const_app_one _ _
  choose σ hσ₂ hσ₀ hσp using fun i : Fin n =>
    exists_triangle_over p (a i) (b i) (hab i) (S.σ 1 (w.app _ (rayEdge i).edge))
      ((δ_comp_σ_succ_apply (i := 1) _).trans (hpa i).symm)
      (by
        rw [hpb]
        refine (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans (congrArg (S.σ 0) ?_)
        rw [← δ_naturality_apply, (rayEdge i).tgt_eq])
  have hsq : ∀ i, ι₀ ≫ squareCollapse ≫ SSet.yonedaEquiv.symm (σ i) =
      (SSet.const c : Δ[1] ⟶ X) := fun i => by
    have h0 : (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ squareCollapse =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by ext d t; rfl
    rw [reassoc_of% h0, const_comp]
    refine congrArg SSet.const ?_
    rw [← ha₁ i, ← hσ₂ i, ← yonedaEquiv_symm_app_zero, ← yonedaEquiv_symm_δ]
    exact congrArg (fun z => (SSet.yonedaEquiv.symm (σ i)).app _ z)
      (stdSimplex.ext _ _ fun _ => rfl)
  let φ := desc (SSet.const c : Δ[1] ⟶ X)
    (fun i => squareCollapse ≫ SSet.yonedaEquiv.symm (σ i)) hsq
  have hray : ∀ i, alongRay φ i = squareCollapse ≫ SSet.yonedaEquiv.symm (σ i) :=
    ray_desc _ _ hsq
  obtain ⟨m, hm⟩ := exists_sections_hom hp φ
    (comp_eq_fst_comp
      (by
        rw [centre_desc, const_comp]
        refine congrArg SSet.const ?_
        rw [← SSet.yonedaEquiv_comp, Category.assoc, family_comp, lift_fst_assoc, const_comp,
          SSet.yonedaEquiv_const])
      fun i => by
        have e : squareCollapse ≫ SSet.stdSimplex.σ (1 : Fin 2) = snd Δ[1] Δ[1] := by
          ext d ⟨s, t⟩
          refine stdSimplex.ext _ _ fun j => ?_
          change Fin.predAbove (1 : Fin 2) (if stdSimplex.asOrderHom t j = 0 then (0 : Fin 3)
            else if stdSimplex.asOrderHom s j = 0 then 1 else 2) = stdSimplex.asOrderHom t j
          generalize stdSimplex.asOrderHom t j = t'
          generalize stdSimplex.asOrderHom s j = s'
          revert t' s'
          decide
        rw [hray, Category.assoc, yonedaEquiv_symm_comp, hσp,
          ← stdSimplex.σ_comp_yonedaEquiv_symm, reassoc_of% e]
        congr 1
        exact SSet.yonedaEquiv.injective (by
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl))
    fun i t => by
      obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      rw [hray]
      fin_cases t
      · change IsCoCartesianEdge p (SSet.yonedaEquiv
          (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) ≫ _))
        have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) ≫
            squareCollapse = stdSimplex.δ (2 : Fin 3) := by
          ext d s
          refine stdSimplex.ext _ _ fun j => ?_
          change (if stdSimplex.asOrderHom s j = 0 then (0 : Fin 3) else if (0 : Fin 2) = 0
            then 1 else 2) = (2 : Fin 3).succAbove (stdSimplex.asOrderHom s j)
          generalize stdSimplex.asOrderHom s j = s'
          revert s'
          decide
        rw [reassoc_of% e, yonedaEquiv_symm_δ, Equiv.apply_symm_apply, hσ₂]
        exact isCoCartesianEdge_component_family x' i v₀
      · change IsCoCartesianEdge p (SSet.yonedaEquiv
          (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫ _))
        have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫
            squareCollapse = stdSimplex.δ (1 : Fin 3) := by
          ext d s
          refine stdSimplex.ext _ _ fun j => ?_
          change (if stdSimplex.asOrderHom s j = 0 then (0 : Fin 3) else if (1 : Fin 2) = 0
            then 1 else 2) = (1 : Fin 3).succAbove (stdSimplex.asOrderHom s j)
          generalize stdSimplex.asOrderHom s j = s'
          revert s'
          decide
        rw [reassoc_of% e, yonedaEquiv_symm_δ, Equiv.apply_symm_apply]
        refine IsCoCartesianEdge.long_of_triangle hp _
          (hσ₂ i ▸ isCoCartesianEdge_component_family x' i v₀) ?_
        rw [hσ₀]
        obtain ⟨I⟩ := hinv
        exact isCoCartesianEdge_of_isInvertibleEdge hp (Edge.mk' (b i))
          ⟨(I.map (Pi.π (fun i => (fibre p (w.app _ (leaf i)) : SSet.{u})) i ≫
            (fibre p (w.app _ (leaf i))).ι)).ofEq rfl⟩
  refine ⟨SSet.yonedaEquiv m, ?_, ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [← yonedaEquiv_symm_δ, Equiv.symm_apply_apply]
    refine sections_hom_ext ?_
    rw [family_precomp, hm]
    refine hom_ext ?_ fun i => ?_
    · have e : lift (SSet.const (centre n)) (𝟙 (Δ[0] : SSet.{u})) ≫
          Star.{u} n ◁ stdSimplex.δ (1 : Fin 2) =
            stdSimplex.δ 1 ≫ lift (SSet.const (centre n)) (𝟙 Δ[1]) := by ext <;> rfl
      rw [reassoc_of% e, centre_desc, comp_const]
      exact SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const c)
    · have e : (lift (snd (Δ[0] : SSet.{u}) Δ[1] ≫ ray i) (fst _ _)) ≫
          Star.{u} n ◁ stdSimplex.δ (1 : Fin 2) =
            stdSimplex.δ 1 ▷ Δ[1] ≫ lift (snd _ _ ≫ ray i) (fst _ _) := by ext <;> rfl
      have hcol : lift (SSet.const v₀) (𝟙 Δ[1]) ≫ stdSimplex.δ (1 : Fin 2) ▷ Δ[1] ≫
          squareCollapse = stdSimplex.δ (2 : Fin 3) := by
        ext d s
        refine stdSimplex.ext _ _ fun j => ?_
        change (if stdSimplex.asOrderHom s j = 0 then (0 : Fin 3) else
          if (1 : Fin 2).succAbove 0 = 0 then 1 else 2) =
            (2 : Fin 3).succAbove (stdSimplex.asOrderHom s j)
        generalize stdSimplex.asOrderHom s j = s'
        revert s'
        decide
      have hsnd : 𝟙 ((Δ[0] : SSet.{u}) ⊗ Δ[1]) = snd _ _ ≫ lift (SSet.const v₀) (𝟙 Δ[1]) :=
        CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by rw [Category.id_comp, Category.assoc, lift_snd, Category.comp_id])
      rw [reassoc_of% e]
      change stdSimplex.δ (1 : Fin 2) ▷ Δ[1] ≫ alongRay φ i = alongRay (family x') i
      rw [hray]
      refine ((Category.id_comp _).symm.trans ?_).trans (Category.id_comp _)
      rw [hsnd, Category.assoc, Category.assoc]
      congr 1
      rw [reassoc_of% hcol]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_symm_δ, Equiv.apply_symm_apply, hσ₂]
  · apply SSet.yonedaEquiv.symm.injective
    rw [← yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
    refine Pi.hom_ext _ _ fun i => ?_
    rw [← cancel_mono (fibre p (w.app _ (leaf i))).ι, evalLeaves, Category.assoc m, Pi.lift_π,
      Category.assoc, comp_evalVertex_ι, hm, ← ι₁_alongRay, hray]
    have hι₁ : (ι₁ : (Δ[1] : SSet.{u}) ⟶ _) ≫ squareCollapse = stdSimplex.δ (0 : Fin 3) := by
      ext d s
      refine stdSimplex.ext _ _ fun j => ?_
      change (if (1 : Fin 2) = 0 then (0 : Fin 3) else
        if stdSimplex.asOrderHom s j = 0 then 1 else 2) =
          (0 : Fin 3).succAbove (stdSimplex.asOrderHom s j)
      generalize stdSimplex.asOrderHom s j = s'
      revert s'
      decide
    rw [reassoc_of% hι₁, yonedaEquiv_symm_δ, hσ₀]
    exact (yonedaEquiv_symm_comp e _).symm.trans (Category.assoc _ _ _).symm

end Star

end InfinityCat
