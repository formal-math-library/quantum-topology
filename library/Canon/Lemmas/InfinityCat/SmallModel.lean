import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.InfinityCat.SmallModelHomotopy
import Canon.Lemmas.InfinityCat.SmallModelSubcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# Small models of quasicategories with small fillers

Let `X` be a quasicategory with small fillers up to homotopy and `S` a small set of vertices.
Adding countably often representatives of the classes of fillers gives a small simplicial subset
`J` on the vertices of `S` to which every diagram with vertices in `S` deforms, relative to any
part with all vertices that already lies in `J`.  In particular maps on finite simplicial sets
have small extensions up to homotopy.

## Main results

* `InfinityCat.HasSmallFillers.exists_smallModel`: the small model.
* `InfinityCat.HasSmallFillers.exists_smallModel_of_vertices`: the small model on a small set of
  vertices.
* `InfinityCat.HasSmallFillers.hasSmallExtensions`: small extensions on finite simplicial sets.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {X B Y Y' : SSet.{u}}

/-- A homotopy, as a map to the simplicial set of arrows. -/
noncomputable def toPath (H : Y ⊗ Δ[1] ⟶ X) : Y ⟶ (ihom Δ[1]).obj X :=
  curry (lift (snd Δ[1] Y) (fst Δ[1] Y) ≫ H)

/-- A map to the simplicial set of arrows, as a homotopy. -/
noncomputable def ofPath (a : Y ⟶ (ihom Δ[1]).obj X) : Y ⊗ Δ[1] ⟶ X :=
  lift (snd Y Δ[1]) (fst Y Δ[1]) ≫ uncurry a

/-- The homotopy of the map of a homotopy is that homotopy. -/
theorem ofPath_toPath (H : Y ⊗ Δ[1] ⟶ X) : ofPath (toPath H) = H := by
  rw [ofPath, toPath, uncurry_curry, comp_lift_assoc, lift_snd, lift_fst, lift_fst_snd,
    Category.id_comp]

/-- The map of the homotopy of a map is that map. -/
theorem toPath_ofPath (a : Y ⟶ (ihom Δ[1]).obj X) : toPath (ofPath a) = a := by
  rw [ofPath, toPath, comp_lift_assoc, lift_snd, lift_fst, lift_fst_snd, Category.id_comp,
    curry_uncurry]

/-- The homotopy of a restricted map is the restricted homotopy. -/
theorem ofPath_comp (i : Y' ⟶ Y) (a : Y ⟶ (ihom Δ[1]).obj X) :
    ofPath (i ≫ a) = (i ▷ Δ[1]) ≫ ofPath a := by
  rw [ofPath, ofPath, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  rfl

/-- The map of a restricted homotopy is the restricted map. -/
theorem comp_toPath (i : Y' ⟶ Y) (H : Y ⊗ Δ[1] ⟶ X) : i ≫ toPath H = toPath ((i ▷ Δ[1]) ≫ H) := by
  rw [← toPath_ofPath (i ≫ toPath H), ofPath_comp, ofPath_toPath]

/-- The beginning of the map of a homotopy. -/
theorem toPath_arrowEnd_zero (H : Y ⊗ Δ[1] ⟶ X) : toPath H ≫ arrowEnd X 0 = ι₀ ≫ H :=
  arrowsFrom.comp_arrowEnd H 0

/-- The end of the map of a homotopy. -/
theorem toPath_arrowEnd_one (H : Y ⊗ Δ[1] ⟶ X) : toPath H ≫ arrowEnd X 1 = ι₁ ≫ H :=
  arrowsFrom.comp_arrowEnd H 1

/-- The beginning of the homotopy of a map. -/
theorem ι₀_ofPath (a : Y ⟶ (ihom Δ[1]).obj X) : ι₀ ≫ ofPath a = a ≫ arrowEnd X 0 := by
  rw [← toPath_arrowEnd_zero, toPath_ofPath]

/-- The end of the homotopy of a map. -/
theorem ι₁_ofPath (a : Y ⟶ (ihom Δ[1]).obj X) : ι₁ ≫ ofPath a = a ≫ arrowEnd X 1 := by
  rw [← toPath_arrowEnd_one, toPath_ofPath]

/-- The arrows that end in `J` and whose vertices are degenerate edges. -/
noncomputable def pathsInto (J : X.Subcomplex) : ((ihom Δ[1]).obj X).Subcomplex :=
  J.preimage (arrowEnd X 1) ⊓
    fullSubcomplex _ {q | ∃ z : X _⦋0⦌, homotopyTrace (ofPath (𝟙 _)) q = X.σ 0 z}

/-- The map of a homotopy lands in the arrows into `J` when the homotopy ends in `J` and its
edges at all vertices are degenerate. -/
theorem range_toPath_le (J : X.Subcomplex) (H : Y ⊗ Δ[1] ⟶ X)
    (hJ : Subcomplex.range (ι₁ ≫ H) ≤ J)
    (hdeg : ∀ y : Y _⦋0⦌, ∃ z : X _⦋0⦌, homotopyTrace H y = X.σ 0 z) :
    Subcomplex.range (toPath H) ≤ pathsInto J := by
  rintro d _ ⟨y, rfl⟩
  refine ⟨hJ d ⟨y, ?_⟩, fun v => ?_⟩
  · exact (congrArg (fun φ : Y ⟶ X => φ.app d y) (toPath_arrowEnd_one H)).symm
  · obtain ⟨z, hz⟩ := hdeg (Y.map v.op y)
    refine ⟨z, ?_⟩
    rw [← NatTrans.naturality_apply (toPath H) v.op y, ← homotopyTrace_whiskerRight,
      ← ofPath_comp, Category.comp_id, ofPath_toPath]
    exact hz

/-- The homotopy of a map to the arrows into `J` has degenerate edges at all vertices. -/
theorem homotopyTrace_pathsInto {J : X.Subcomplex} (a : Y ⟶ (pathsInto J : SSet.{u}))
    (y : Y _⦋0⦌) : ∃ z : X _⦋0⦌, homotopyTrace (ofPath (a ≫ (pathsInto J).ι)) y = X.σ 0 z := by
  obtain ⟨z, hz⟩ := (a.app _ y).2.2 (𝟙 _)
  refine ⟨z, Eq.trans ?_ hz⟩
  rw [op_id, Functor.map_id_apply]
  refine Eq.trans ?_ (homotopyTrace_whiskerRight (a ≫ (pathsInto J).ι) (ofPath (𝟙 _)) y)
  rw [← ofPath_comp, Category.comp_id]

namespace HasSmallFillers

variable [Quasicategory X]

/-- A small model: a simplicial subset with small sets of simplices is contained in one, with the
same vertices, to which maps deform relative to any part with all vertices that lands in it. -/
theorem exists_smallModel (hX : HasSmallFillers.{w} X) (J₀ : X.Subcomplex)
    (h₀ : ∀ d, Small.{w} (J₀.obj d)) :
    ∃ J : X.Subcomplex, J₀ ≤ J ∧ (∀ d, Small.{w} (J.obj d)) ∧
      (∀ x, x ∈ J.obj (op ⦋0⦌) → x ∈ J₀.obj (op ⦋0⦌)) ∧
      ∀ (B : SSet.{u}) (A : B.Subcomplex), (∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) →
        ∀ f : B ⟶ X, Subcomplex.range (A.ι ≫ f) ≤ J →
          ∃ g : B ⟶ X, Subcomplex.range g ≤ J ∧ RelHomotopic A f g := by
  choose R hR hRσ hRcov using hX
  let values : ∀ i, ((∂Δ[i + 1] : SSet.{u}) ⟶ X) → Set (Σ n, X _⦋n⦌) := fun i σ =>
    (fun r : Δ[i + 1] ⟶ X => (⟨i + 1, SSet.yonedaEquiv r⟩ : Σ n, X _⦋n⦌)) '' R i σ
  obtain ⟨J₁, hJ₀₁, hJ₁, hclosed⟩ := exists_closed_subcomplex.{w} J₀ h₀
    (fun i => (∂Δ[i + 1] : SSet.{u})) values fun i σ => by
      have := hR i σ
      exact small_image _ _
  let P : Set (X _⦋0⦌) := J₀.obj (op ⦋0⦌)
  let J : X.Subcomplex := J₁ ⊓ fullSubcomplex X P
  refine ⟨J, le_inf hJ₀₁ fun d x hx v => J₀.map v.op hx, fun d => ?_, fun x hx => ?_, ?_⟩
  · have := hJ₁ d
    exact small_subset (fun x hx => hx.1 : (J.obj d : Set _) ⊆ J₁.obj d)
  · have := hx.2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this
  intro B A hA f₀ hf₀
  let Z := pathsInto J
  have hconst : Subcomplex.range (toPath (fst (A : SSet.{u}) Δ[1] ≫ A.ι ≫ f₀)) ≤ Z :=
    range_toPath_le J _ (by rw [ι₁_fst_assoc]; exact hf₀)
      fun y => ⟨_, homotopyTrace_fst _ y⟩
  obtain ⟨F, hF, hFv⟩ := EdgeExtension.exists_lift_of_boundaries (Z.ι ≫ arrowEnd X 0) hA
    (Subcomplex.lift _ hconst) f₀
    (by rw [← Category.assoc, Subcomplex.lift_ι, toPath_arrowEnd_zero, ι₀_fst_assoc])
    fun n b _ _ a ha _ => by
      let φ : Δ[n + 1] ⟶ X := SSet.yonedaEquiv.symm b ≫ f₀
      let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
      have hD : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, v ∈ D.obj (op ⦋0⦌) := fun v => by
        simp [D, boundary_obj_eq_univ]
      let H₀ : (D : SSet.{u}) ⊗ Δ[1] ⟶ X := ofPath (a ≫ Z.ι)
      have hH₀ : ι₀ ≫ H₀ = D.ι ≫ φ := by rw [ι₀_ofPath, Category.assoc]; exact ha
      obtain ⟨K, hK, hK₀⟩ := exists_cylinder_zero D hD H₀ φ hH₀ fun m c hc =>
        homotopyTrace_pathsInto a _
      have hσ : Subcomplex.range (ι₁ ≫ H₀) ≤ J := by
        rintro d _ ⟨y, rfl⟩
        rw [ι₁_ofPath]
        exact (a.app d y).2.1
      obtain ⟨r, hr, hrel⟩ := hRcov n (ι₁ ≫ H₀) (ι₁ ≫ K) (by
        rw [← ι₁_comp_assoc, hK])
      have hrA := hRσ n _ r hr
      have hrJ : Subcomplex.range r ≤ J := by
        have hP : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, r.app _ v ∈ P := fun v => by
          have h : r.app _ v = (ι₁ ≫ H₀).app _ ⟨v, hD v⟩ :=
            congrArg (fun ψ => ψ.app _ ⟨v, hD v⟩) hrA
          have h' := (hσ _ ⟨⟨v, hD v⟩, h.symm⟩).2 (𝟙 _)
          rwa [op_id, Functor.map_id_apply] at h'
        have h₁ : Subcomplex.range r ≤ J₁ := by
          have h := hclosed n (ι₁ ≫ H₀) (hσ.trans inf_le_left) _ ⟨r, hr, rfl⟩
          rw [Subcomplex.range_eq_ofSimplex]
          exact (Subcomplex.ofSimplex_le_iff _ _).2 h
        refine le_inf h₁ ?_
        rintro d _ ⟨y, rfl⟩ v
        rw [← NatTrans.naturality_apply r v.op y]
        exact hP _
      obtain ⟨W, hWK, hW₀, hW⟩ := RelHomotopic.exists_change_end hD K (hrel.symm hD)
      have hWD : (D.ι ▷ Δ[1]) ≫ W = H₀ := hWK.trans hK
      have hZ : Subcomplex.range (toPath W) ≤ Z := by
        refine range_toPath_le J _ (by rw [hW]; exact hrJ) fun y => ?_
        obtain ⟨z, hz⟩ := homotopyTrace_pathsInto a ⟨y, hD y⟩
        refine ⟨z, Eq.trans ?_ hz⟩
        exact (homotopyTrace_whiskerRight D.ι _ ⟨y, hD y⟩).symm.trans
          (congrArg (homotopyTrace · _) hWD)
      refine ⟨Subcomplex.lift _ hZ, ?_, ?_⟩
      · rw [← cancel_mono Z.ι, Category.assoc, Subcomplex.lift_ι, comp_toPath, hWD,
          toPath_ofPath]
      · rw [← Category.assoc, Subcomplex.lift_ι, toPath_arrowEnd_zero, hW₀, hK₀]
  refine ⟨ι₁ ≫ ofPath (F ≫ Z.ι), ?_, ofPath (F ≫ Z.ι), ?_, rfl, ?_⟩
  · rintro d _ ⟨y, rfl⟩
    rw [ι₁_ofPath]
    exact (F.app d y).2.1
  · rw [ι₀_ofPath, Category.assoc, hFv]
  · rw [← ofPath_comp, ← Category.assoc, hF, Subcomplex.lift_ι, ofPath_toPath]

/-- The small model on a small set of vertices: every map all of whose vertices lie in `S`
deforms, relative to any part with all vertices that lands in the model, into the model. -/
theorem exists_smallModel_of_vertices (hX : HasSmallFillers.{w} X) (S : Set (X _⦋0⦌))
    [Small.{w} S] :
    ∃ J : X.Subcomplex, (∀ d, Small.{w} (J.obj d)) ∧ (∀ x, x ∈ J.obj (op ⦋0⦌) ↔ x ∈ S) ∧
      ∀ (B : SSet.{u}) (A : B.Subcomplex), (∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) →
        ∀ f : B ⟶ X, Subcomplex.range (A.ι ≫ f) ≤ J →
          ∃ g : B ⟶ X, Subcomplex.range g ≤ J ∧ RelHomotopic A f g := by
  obtain ⟨J₀, h₀, hS, hS'⟩ := exists_small_subcomplex_of_vertices.{w} S
  obtain ⟨J, hJ₀, hJ, hvert, hmodel⟩ := hX.exists_smallModel J₀ h₀
  refine ⟨J, hJ, fun x => ⟨fun hx => ?_, fun hx => hJ₀ _ (hS' x hx)⟩, hmodel⟩
  have h := hS _ (hvert x hx) (𝟙 _)
  rwa [op_id, Functor.map_id_apply] at h

/-- Maps to a quasicategory with small fillers on a finite simplicial set with all the vertices
of a larger finite one have small extensions to it up to homotopy. -/
theorem hasSmallExtensions (hX : HasSmallFillers.{w} X) [B.Finite] (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (a : (A : SSet.{u}) ⟶ X) :
    HasSmallExtensions.{w} A a := by
  have h₀ : ∀ d, Small.{w} ((Subcomplex.range a).obj d) := fun d =>
    Countable.toSmall ((Subcomplex.range a : SSet.{u}).obj d)
  obtain ⟨J, hJ₀, hJ, -, hmodel⟩ := hX.exists_smallModel _ h₀
  have : Small.{w} (B ⟶ (J : SSet.{u})) := small_hom_of_finite hJ
  refine ⟨{g | Subcomplex.range g ≤ J ∧ A.ι ≫ g = a},
    small_of_injective (f := fun g => Subcomplex.lift g.1 g.2.1)
      fun g g' h => Subtype.ext ?_, fun g hg => hg.2, fun f hf => ?_⟩
  · rw [← Subcomplex.lift_ι g.1 g.2.1, ← Subcomplex.lift_ι g'.1 g'.2.1]
    exact congrArg (· ≫ J.ι) h
  · obtain ⟨g, hg, hfg⟩ := hmodel B A hA f (hf.symm ▸ hJ₀)
    exact ⟨g, ⟨hg, hfg.comp_eq.trans hf⟩, hfg⟩

end HasSmallFillers

end InfinityCat
