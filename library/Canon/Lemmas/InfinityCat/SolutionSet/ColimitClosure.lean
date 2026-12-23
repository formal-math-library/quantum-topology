import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.SolutionSet.CellCoordinates

/-!
# Small simplicial subsets closed under colimits of diagrams with few cells

Let `D` be a quasicategory with small colimits and `κ` a regular cardinal.  Every small
simplicial subset lies in a small one that contains fillers of its inner horns and, for every
diagram in it with fewer than `κ` nondegenerate simplices, a colimit cocone on an isomorphic
shape.  The diagrams need not be injective: they become simplicial subsets of the product of `D`
with a small simplicial set, in which the closure is taken.

## Main results

* `InfinityCat.exists_small_colimitClosed_subcomplex`: the closure.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A small simplicial subset above a given one, closed under inner horns and under colimit
cocones of diagrams with fewer than `κ` nondegenerate simplices. -/
theorem exists_small_colimitClosed_subcomplex [UnivLE.{w, u}] {D : SSet.{u}} [Quasicategory D]
    {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hD : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K D)
    (L₀ : D.Subcomplex) (h₀ : ∀ d, Small.{w} (L₀.obj d)) :
    ∃ L : D.Subcomplex, L₀ ≤ L ∧ (∀ d, Small.{w} (L.obj d)) ∧
      (∀ (n : ℕ) (i : Fin (n + 3)) (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ D), 0 < i →
        i < Fin.last (n + 2) → Subcomplex.range σ ≤ L →
          ∃ τ : Δ[n + 2] ⟶ D, (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ τ = σ ∧
            Subcomplex.range τ ≤ L) ∧
      ∀ (A : SSet.{u}) (g : A ⟶ D), HasCardinalLT (Σ n, A.nonDegenerate n) κ →
        Subcomplex.range g ≤ L → ∃ (B : SSet.{u}) (φ : A ≅ B) (h : B ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌),
          ι₀ ≫ h = φ.inv ≫ g ∧ IsColimitCocone h x ∧ Subcomplex.range h ≤ L ∧
            x ∈ L.obj (op ⦋0⦌) := by
  classical
  obtain ⟨W, hW, hW₀, hemb⟩ := exists_small_embedding.{w, u} hκ.pos.ne'
  let P : SSet.{u} := D ⊗ W
  let p : P ⟶ D := fst D W
  have hpre : ∀ X : D.Subcomplex, (∀ d, Small.{w} (X.obj d)) →
      ∀ d, Small.{w} ((X.preimage p).obj d) := fun X hX d => by
    have := hX d
    have := hW d
    exact small_of_injective (β := X.obj d × W.obj d)
      (f := fun z => (⟨z.1.1, z.2⟩, z.1.2)) fun z z' h =>
        Subtype.ext (Prod.ext (congrArg (fun q => q.1.1) h :) (congrArg Prod.snd h :))
  have hrange : ∀ {Y : SSet.{u}} (f : Y ⟶ D), (∀ d, Small.{w} (Y.obj d)) →
      ∀ d, Small.{w} ((Subcomplex.range f).obj d) := fun {Y} f hY d => by
    have := hY d
    exact small_range _
  -- colimits
  have hcolim : ∀ B : P.Subcomplex, ∃ (h : (B : SSet.{u}) ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌),
      HasCardinalLT (Σ n, (B : SSet.{u}).nonDegenerate n) κ →
        ι₀ ≫ h = B.ι ≫ p ∧ IsColimitCocone h x := fun B => by
    by_cases hB : HasCardinalLT (Σ n, (B : SSet.{u}).nonDegenerate n) κ
    · obtain ⟨h, x, hh₀, hh⟩ := hD _ (small_obj_of_hasCardinalLT hB) (B.ι ≫ p)
      exact ⟨h, x, fun _ => ⟨hh₀, hh⟩⟩
    · have : Small.{w} PUnit.{u + 1} := Countable.toSmall _
      obtain ⟨h, x, -, -⟩ := hD ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
        (fun d => by
          have : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj d) :=
            ⟨fun z => z.2⟩
          infer_instance) (Subcomplex.isInitialBot.to D)
      exact ⟨fst _ _ ≫ B.ι ≫ p, x, fun h' => (hB h').elim⟩
  choose h x hhx using hcolim
  -- fillers
  have hhorn : ∀ (n : ℕ) (i : Fin (n + 3)) (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ D),
      ∃ Z : D.Subcomplex, (∀ d, Small.{w} (Z.obj d)) ∧ (0 < i → i < Fin.last (n + 2) →
        ∃ τ : Δ[n + 2] ⟶ D, (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ τ = σ ∧
          Subcomplex.range τ ≤ Z) := fun n i σ => by
    by_cases hi : 0 < i ∧ i < Fin.last (n + 2)
    · obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling hi.1 hi.2 σ
      exact ⟨Subcomplex.range τ, hrange τ fun d => Countable.toSmall _,
        fun _ _ => ⟨τ, hτ.symm, le_rfl⟩⟩
    · exact ⟨⊥, fun d => by
        have : IsEmpty ((⊥ : D.Subcomplex).obj d) := ⟨fun z => z.2⟩
        infer_instance, fun h₁ h₂ => (hi ⟨h₁, h₂⟩).elim⟩
  choose Z hZs hZ using hhorn
  let Horn (B : P.Subcomplex) :=
    Σ n : ℕ, Σ i : Fin (n + 3), (Λ[n + 2, i] : SSet.{u}) ⟶ (B : SSet.{u})
  let X (B : P.Subcomplex) : D.Subcomplex :=
    Subcomplex.range (h B) ⊔ Subcomplex.ofSimplex (x B) ⊔
      ⨆ q : Horn B, Z q.1 q.2.1 (q.2.2 ≫ B.ι ≫ p)
  have hX : ∀ B : P.Subcomplex, HasCardinalLT (Σ n, (B : SSet.{u}).nonDegenerate n) κ →
      ∀ d, Small.{w} ((X B).obj d) := fun B hB d => by
    have hBs := small_obj_of_hasCardinalLT hB
    have : Small.{w} (Horn B) := by
      have h1 : ∀ n (i : Fin (n + 3)),
          Small.{w} ((Λ[n + 2, i] : SSet.{u}) ⟶ (B : SSet.{u})) :=
        fun n i => small_hom_of_finite hBs
      infer_instance
    have := hrange (h B) (fun d => by
      have := hBs d
      have : Small.{w} ((Δ[1] : SSet.{u}).obj d) := Countable.toSmall _
      change Small.{w} ((B : SSet.{u}).obj d × (Δ[1] : SSet.{u}).obj d)
      infer_instance) d
    have := small_ofSimplex_obj.{w} (x B) d
    have := small_iSup_obj.{w} (fun q : Horn B => Z q.1 q.2.1 (q.2.2 ≫ B.ι ≫ p))
      (fun q => hZs _ _ _) d
    exact @small_union.{w} _ _ _ (small_union.{w} _ _) _
  obtain ⟨J, hJ₀, hJs, hJ⟩ := exists_closed_of_hasCardinalLT hκ (L₀.preimage p) (hpre L₀ h₀)
    (fun B => (X B).preimage p) fun B hB => hpre _ (hX B hB)
  let L : D.Subcomplex :=
    { obj := fun d => {z | ∀ (d' : SimplexCategoryᵒᵖ) (θ : d ⟶ d') (w : W.obj d'),
        ((D.map θ z, w) : P.obj d') ∈ J.obj d'}
      map := fun θ z hz d' θ' w => by
        rw [← Functor.map_comp_apply]
        exact hz d' _ w }
  have hle : ∀ Y : D.Subcomplex, Y.preimage p ≤ J → Y ≤ L := fun Y hY d z hz d' θ w =>
    hY d' (show D.map θ z ∈ Y.obj d' from Y.map θ hz)
  -- a diagram in `L` with few cells lifts to `J`
  have hlift : ∀ (A : SSet.{u}) (g : A ⟶ D), HasCardinalLT (Σ n, A.nonDegenerate n) κ →
      Subcomplex.range g ≤ L → ∃ (B : P.Subcomplex) (φ : A ≅ (B : SSet.{u})),
        HasCardinalLT (Σ n, (B : SSet.{u}).nonDegenerate n) κ ∧ X B ≤ L ∧
          φ.hom ≫ B.ι ≫ p = g := fun A g hA hg => by
    obtain ⟨e, he⟩ := hemb A hA
    let f : A ⟶ P := lift g e
    have : Mono f := mono_of_mono_fac (lift_snd g e)
    have hBκ := hasCardinalLT_nonDegenerate_range f hA
    have hfJ : Subcomplex.range f ≤ J := by
      rintro d _ ⟨a, rfl⟩
      have := hg d ⟨a, rfl⟩ d (𝟙 d) (e.app d a)
      rwa [Functor.map_id_apply] at this
    have : IsIso (Subcomplex.toRange f) := isIso_of_mono_of_epi _
    exact ⟨_, asIso (Subcomplex.toRange f), hBκ, hle _ (hJ _ hfJ hBκ), by
      rw [asIso_hom, Subcomplex.toRange_ι_assoc, lift_fst]⟩
  refine ⟨L, hle _ hJ₀, fun d => ?_, fun n i σ h0 hn hσ => ?_, fun A g hA hg => ?_⟩
  · have := hJs d
    obtain ⟨w₀⟩ := hW₀ d
    refine small_of_injective (β := J.obj d) (f := fun z => ⟨(z.1, w₀), by
      have := z.2 d (𝟙 d) w₀
      rwa [Functor.map_id_apply] at this⟩) fun z z' hzz => ?_
    exact Subtype.ext (congrArg (fun q => q.1.1) hzz)
  · obtain ⟨B, φ, -, hB, hφ⟩ :=
      hlift _ σ (hasCardinalLT_nonDegenerate_of_finite hκ) hσ
    obtain ⟨τ, hτ, hτZ⟩ := hZ n i (φ.hom ≫ B.ι ≫ p) h0 hn
    exact ⟨τ, hτ.trans hφ, hτZ.trans ((le_iSup (fun q : Horn B => Z q.1 q.2.1 (q.2.2 ≫ B.ι ≫ p))
      ⟨n, i, φ.hom⟩).trans (le_sup_right.trans hB))⟩
  · obtain ⟨B, φ, hBκ, hB, hφ⟩ := hlift A g hA hg
    exact ⟨_, φ, h B, x B, by rw [(hhx B hBκ).1, ← hφ, φ.inv_hom_id_assoc], (hhx B hBκ).2,
      (le_sup_left.trans le_sup_left).trans hB,
      ((le_sup_right.trans le_sup_left).trans hB) _ (Subcomplex.mem_ofSimplex_obj _)⟩

end InfinityCat
