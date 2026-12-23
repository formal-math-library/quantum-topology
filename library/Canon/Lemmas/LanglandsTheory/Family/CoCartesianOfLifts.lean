import Canon.Lemmas.LanglandsTheory.Family.LocalTriangles
import Canon.Lemmas.LanglandsTheory.Hecke.CompositeLifts
import Canon.Lemmas.InfinityCat.CoCartesianComposition

/-!
# CoCartesian fibrations below coCartesian fibrations

An inner fibration over the nerve of a category is a coCartesian fibration when a coCartesian
fibration over the nerve of a category with a retraction to it maps to it, carries coCartesian
edges to edges that fill horns over their images, and every object is the image of an object over
the section: composites are compared with images of composites by triangles over identities.

## Main results

* `LanglandsTheory.isCoCartesianFibration_of_lifts`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace LanglandsTheory

variable {D D' : Type u} [Category.{0} D] [Category.{0} D'] {X Y : SSet.{u}}
  {p : X ⟶ nerve D'} {q : Y ⟶ nerve D} {K : Y ⟶ X} {Φ : D ⥤ D'}

/-- **An inner fibration below a coCartesian fibration is coCartesian** if coCartesian edges go to
edges that fill horns over their images and objects lift over a section of the base. -/
theorem isCoCartesianFibration_of_lifts (hp : InnerFibration p) (hq : IsCoCartesianFibration q)
    (hK : K ≫ p = q ≫ nerveMap Φ)
    (hloc : ∀ e, IsCoCartesianEdge q e → FillsHornsOverEdge p (K.app _ e))
    (ψ : D' ⥤ D) (hψ : ψ ⋙ Φ = 𝟭 D')
    (hsurj : ∀ x : X _⦋0⦌, ∃ y, K.app _ y = x ∧ q.app _ y = (nerveMap ψ).app _ (p.app _ x)) :
    IsCoCartesianFibration p := by
  have := hq.1
  have : Quasicategory Y := quasicategory_of_innerFibration q
  have : Quasicategory X := quasicategory_of_innerFibration p
  have hKp : ∀ {m : ℕ} (y : Y _⦋m⦌), p.app _ (K.app _ y) = (nerveMap Φ).app _ (q.app _ y) :=
    fun y => ConcreteCategory.congr_hom (NatTrans.congr_app hK _) y
  have hret : ∀ {m : ℕ} (z : (nerve D') _⦋m⦌),
      (nerveMap Φ).app _ ((nerveMap ψ).app _ z) = z := fun {m} z =>
    (congrArg (fun F : D' ⥤ D' => (z : ComposableArrows D' m) ⋙ F) hψ).trans rfl
  have lift : ∀ (x : X _⦋0⦌) (f : (nerve D') _⦋1⦌), (nerve D').δ 1 f = p.app _ x →
      ∃ (y₀ y₁ : Y _⦋0⦌) (e : Edge y₀ y₁), K.app _ y₀ = x ∧
        q.app _ e.edge = (nerveMap ψ).app _ f ∧ p.app _ (K.app _ e.edge) = f ∧
          IsCoCartesianEdge q e.edge := fun x f hf => by
    obtain ⟨y, hy, hqy⟩ := hsurj x
    obtain ⟨e, he₁, he₂, he⟩ := hq.2 y ((nerveMap ψ).app _ f)
      (by rw [← δ_naturality_apply, hf, hqy])
    exact ⟨y, _, Edge.mk e he₁ rfl, hy, he₂,
      (hKp _).trans ((congrArg _ he₂).trans (hret f)), he⟩
  refine ⟨hp, fun x f hf => ?_⟩
  obtain ⟨y₀, y₁, a, rfl, ha, hpa, hac⟩ := lift x f hf
  refine ⟨K.app _ a.edge, by rw [← δ_naturality_apply, a.src_eq], hpa, ?_⟩
  refine CompositeLifts.isCoCartesianEdge_of_comp (L := FillsHornsOverEdge p) hp (fun _ h => h)
    (fun z g hg => ?_) (hloc _ hac) fun t ht₂ hb => ?_
  · obtain ⟨z₀, z₁, e, rfl, -, he, hec⟩ := lift z g hg
    exact ⟨_, by rw [← δ_naturality_apply, e.src_eq], he, hloc _ hec⟩
  -- the coCartesian edge over the second arrow
  have hsrc : X.δ 1 (X.δ 0 t) = K.app _ y₁ := by
    have h : X.δ 1 (X.δ 0 t) = X.δ 0 (X.δ 2 t) :=
      (δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) t).symm
    rw [h, ht₂, ← δ_naturality_apply, a.tgt_eq]
  have hqy : q.app _ y₁ = (nerveMap ψ).app _ (p.app _ (K.app _ y₁)) := by
    rw [← a.tgt_eq, δ_naturality_apply, ha, δ_naturality_apply K, δ_naturality_apply p,
      δ_naturality_apply (nerveMap ψ), hpa]
  obtain ⟨b, hb₁, hb₂, hbc⟩ := hq.2 y₁ ((nerveMap ψ).app _ (p.app _ (X.δ 0 t)))
    (by rw [← δ_naturality_apply, ← δ_naturality_apply, hsrc, hqy])
  let b' : Edge y₁ (Y.δ 0 b) := Edge.mk b hb₁ rfl
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk a.toTruncated ≫
    Truncated.HomotopyCategory.homMk b'.toTruncated)
  obtain ⟨v⟩ := (TwoCells.nonempty_compStruct_iff a b' c).2 hc.symm
  have hcc : IsCoCartesianEdge q c.edge :=
    v.d₁ ▸ IsCoCartesianEdge.comp_triangle hq.1 v.simplex (v.d₂.symm ▸ hac) (v.d₀.symm ▸ hbc)
  have hpb : p.app _ (K.app _ b) = p.app _ (X.δ 0 t) := by rw [hKp, hb₂, hret]
  -- the triangle between the two edges over the second arrow
  obtain ⟨s, hs₂, hs₁, hs⟩ := exists_triangle_of_fills (K.app _ b) (X.δ 0 t)
    (by rw [hsrc, ← δ_naturality_apply, hb₁]) hpb.symm (hloc _ hbc)
  have hw : FillsHornsOverEdge p (X.δ 0 s) := by
    refine fillsHornsOverEdge_second hp s ?_ (hs₂.symm ▸ hloc _ hbc) (hs₁.symm ▸ hb)
    rw [hs, hs₁, hpb]
  -- the triangle between the long edges
  let B := b'.map K
  let x₂ := X.δ 0 (X.δ 0 t)
  let f₀ : Edge (K.app _ y₁) x₂ := Edge.mk (X.δ 0 t) hsrc rfl
  let f₁ : Edge (K.app _ y₀) x₂ := Edge.mk (X.δ 1 t)
    (by
      refine (δ_comp_δ_apply (S := X) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl t).symm.trans ?_
      exact (congrArg (X.δ 1) ht₂).trans (by rw [← δ_naturality_apply, a.src_eq]))
    (δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl t)
  let w : Edge (K.app _ (Y.δ 0 b)) x₂ := Edge.mk (X.δ 0 s)
    (by
      refine (δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _)
        s).symm.trans ?_
      exact (congrArg (X.δ 0) hs₂).trans (δ_naturality_apply K 0 b).symm)
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl s).symm.trans
      (congrArg (X.δ 0) hs₁))
  have e₁ := (TwoCells.nonempty_compStruct_iff (a.map K) f₀ f₁).1 ⟨Edge.CompStruct.mk t ht₂ rfl rfl⟩
  have e₂ := (TwoCells.nonempty_compStruct_iff B w f₀).1 ⟨Edge.CompStruct.mk s hs₂ rfl hs₁⟩
  have e₃ := (TwoCells.nonempty_compStruct_iff (a.map K) B (c.map K)).1 ⟨v.map K⟩
  obtain ⟨r⟩ := (TwoCells.nonempty_compStruct_iff (c.map K) w f₁).2
    (by rw [← e₁, ← e₂, ← e₃, Category.assoc])
  have hpc : p.app _ (K.app _ c.edge) = p.app _ (X.δ 1 t) := by
    have h : p.app _ (K.app _ v.simplex) = p.app _ t := by
      refine nerve_ext_two ?_ ?_
      · rw [← δ_naturality_apply, ← δ_naturality_apply, ← δ_naturality_apply, v.d₂, ht₂]
      · rw [← δ_naturality_apply, ← δ_naturality_apply, ← δ_naturality_apply, v.d₀]
        exact hpb
    rw [δ_naturality_apply, ← h, ← δ_naturality_apply, ← δ_naturality_apply, v.d₁]
  have hpr : p.app _ r.simplex = (nerve D').σ 1 (p.app _ (X.δ 1 r.simplex)) := by
    refine nerve_ext_two ?_ ?_
    · rw [← δ_naturality_apply, r.d₂, r.d₁]
      exact hpc.trans (δ_comp_σ_succ_apply (1 : Fin 2) _).symm
    · rw [← δ_naturality_apply, r.d₀, r.d₁]
      refine (δ_naturality_apply p 0 s).trans ?_
      rw [hs, hpb]
      refine (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).trans ?_
      refine Eq.trans ?_ (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).symm
      rw [← δ_naturality_apply, ← δ_naturality_apply]
      exact congrArg (fun z => (nerve D').σ 0 (p.app _ z)) f₁.tgt_eq.symm
  have h := fillsHornsOverEdge_long hp r.simplex hpr (r.d₂.symm ▸ hloc _ hcc) (r.d₀.symm ▸ hw)
  rwa [r.d₁] at h

end LanglandsTheory
