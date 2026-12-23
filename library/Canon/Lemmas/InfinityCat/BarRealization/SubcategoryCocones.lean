import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy

/-!
# Cocones in a subcategory

Let `P` be a class of edges of `X` closed under composition and `S` the simplicial subset of the
simplices whose edges lie in `P`.  The cocones in `S` under a diagram of `S` are the cocones in `X`
whose apex varies in `S` and whose legs lie in `P`.

## Main results

* `InfinityCat.BarRealization.exists_comp_postcomp_eq`: cocones with legs in `P` are cocones in `S`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.BarRealization

variable {X K Z : SSet.{u}} {P : Set (X _⦋1⦌)}

/-- The cocones under a diagram all of whose legs lie in a class of edges. -/
def legsIn (p : K ⟶ X) (P : Set (X _⦋1⦌)) : Set ((altSlice p) _⦋0⦌) :=
  {s | ∀ k, altSlice.legEdge s k ∈ P}

/-- The legs of a family of cocones given by a cylinder. -/
theorem legEdge_lift {p : K ⟶ X} (G : (K ⊗ Z) ⊗ Δ[1] ⟶ X) (v : Z ⟶ X)
    (h₀ : ι₀ ≫ G = fst K Z ≫ p) (h₁ : ι₁ ≫ G = snd K Z ≫ v) (z : Z _⦋0⦌) (k : K _⦋0⦌) :
    altSlice.legEdge ((altSlice.lift G v h₀ h₁).app _ z) k =
      (MapEdge.component G h₀ h₁ ((k, z) : (K ⊗ Z : SSet.{u}) _⦋0⦌)).edge := by
  refine Eq.trans ?_ (MapEdge.component_edge G h₀ h₁ ((k, z) : (K ⊗ Z : SSet.{u}) _⦋0⦌)).symm
  have h : (yonedaEquiv.symm z).app _ ((Δ[0] : SSet.{u}).σ 0 (yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) =
      Z.σ 0 z := by
    rw [σ_naturality_apply]
    exact congrArg (Z.σ 0) (yonedaEquiv.apply_symm_apply z)
  exact congrArg (fun y => G.app _ ((K.σ 0 k, y), yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) h

/-- A morphism of cocones gives at every object of the shape two triangles with a common long side:
one is degenerate followed by the leg of the target, the other the leg of the source followed by the
map of the apexes. -/
theorem exists_triangles {p : K ⟶ X} {s s' : (altSlice p) _⦋0⦌} (e : Edge s s')
    (k : K _⦋0⦌) :
    ∃ t t' : X _⦋2⦌, X.δ 2 t = X.σ 0 (p.app _ k) ∧ X.δ 0 t = altSlice.legEdge s' k ∧
      X.δ 2 t' = altSlice.legEdge s k ∧ X.δ 0 t' = (altSlice.forget p).app _ e.edge ∧
      X.δ 1 t = X.δ 1 t' := by
  obtain ⟨G, v, h₀, h₁, hG⟩ := altSlice.exists_lift_eq (𝟙 (altSlice p))
  have hv : v = altSlice.forget p := by
    rw [← altSlice.lift_forget' G v h₀ h₁, hG, Category.id_comp]
  have hleg : ∀ y : (altSlice p) _⦋0⦌,
      (homotopyEdge G ((k, y) : (K ⊗ altSlice p : SSet.{u}) _⦋0⦌)).edge =
        altSlice.legEdge y k := fun y => by
    refine Eq.trans ?_ ((legEdge_lift G v h₀ h₁ y k).symm.trans
      (congrArg (fun φ : altSlice p ⟶ altSlice p => altSlice.legEdge (φ.app _ y) k) hG))
    exact (MapEdge.component_edge G h₀ h₁ ((k, y) : (K ⊗ altSlice p : SSet.{u}) _⦋0⦌)).symm
  let ε := @Edge.mk (K ⊗ altSlice p : SSet.{u}) (k, s) (k, s')
      ((Edge.id k).edge, e.edge) (Prod.ext (Edge.id k).src_eq e.src_eq)
      (Prod.ext (Edge.id k).tgt_eq e.tgt_eq)
  refine ⟨(homotopyUpper G ε).simplex, (homotopyLower G ε).simplex, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(homotopyUpper G ε).d₂]
    refine (congrArg (fun φ : K ⊗ altSlice p ⟶ X => φ.app _ ε.edge) h₀).trans ?_
    exact σ_naturality_apply p 0 k
  · rw [(homotopyUpper G ε).d₀]
    exact hleg s'
  · rw [(homotopyLower G ε).d₂]
    exact hleg s
  · rw [(homotopyLower G ε).d₀]
    exact (congrArg (fun φ : K ⊗ altSlice p ⟶ X => φ.app _ ε.edge) h₁).trans
      (congrArg (fun φ : altSlice p ⟶ X => φ.app _ e.edge) hv)
  · rw [(homotopyUpper G ε).d₁, (homotopyLower G ε).d₁]

/-- Cocones with legs in a class of edges closed under composition, whose apex varies in the
subcategory of that class, are cocones in this subcategory. -/
theorem exists_comp_postcomp_eq (hP : ∀ t : X _⦋2⦌, X.δ 2 t ∈ P → X.δ 0 t ∈ P → X.δ 1 t ∈ P)
    {q : K ⟶ (edgeSubcomplex X P : SSet.{u})} {p : K ⟶ X} (hq : q ≫ (edgeSubcomplex X P).ι = p)
    (f : Z ⟶ altSlice p) (v : Z ⟶ (edgeSubcomplex X P : SSet.{u}))
    (hv : f ≫ altSlice.forget p = v ≫ (edgeSubcomplex X P).ι)
    (hf : ∀ z : Z _⦋0⦌, f.app _ z ∈ legsIn p P) :
    ∃ f' : Z ⟶ altSlice q, f' ≫ altSlice.postcomp (edgeSubcomplex X P).ι hq = f ∧
      f' ≫ altSlice.forget q = v := by
  subst hq
  obtain ⟨G, w, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq f
  obtain rfl : w = v ≫ (edgeSubcomplex X P).ι := (altSlice.lift_forget' _ _ _ _).symm.trans hv
  have hG : Subcomplex.range G ≤ edgeSubcomplex X P := range_le_edgeSubcomplex _ _ fun w =>
    app_mem_of_homotopy G h₀ h₁ hP w (edge_mem_of_mem_edgeSubcomplex (q.app _ w.1.1).2)
      (edge_mem_of_mem_edgeSubcomplex (v.app _ w.1.2).2)
      (legEdge_lift G _ h₀ h₁ (Z.δ 0 w.1.2) (K.δ 0 w.1.1) ▸ hf _ _)
  refine ⟨altSlice.lift (Subcomplex.lift G hG) v ?_ ?_, ?_, altSlice.lift_forget' _ _ _ _⟩
  · rw [← cancel_mono (edgeSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι, h₀,
      Category.assoc]
  · rw [← cancel_mono (edgeSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι, h₁,
      Category.assoc]
  · rw [altSlice.lift_postcomp]
    congr 1

/-- The legs of a cocone in a subcategory lie in its class of edges. -/
theorem postcomp_mem_legsIn {q : K ⟶ (edgeSubcomplex X P : SSet.{u})} {p : K ⟶ X}
    (hq : q ≫ (edgeSubcomplex X P).ι = p) (s : (altSlice q) _⦋0⦌) :
    (altSlice.postcomp (edgeSubcomplex X P).ι hq).app _ s ∈ legsIn p P := fun _ =>
  edge_mem_of_mem_edgeSubcomplex (s.1.1.app _ _).2

/-- The cocones in a subcategory are cocones. -/
instance mono_postcomp_ι {q : K ⟶ (edgeSubcomplex X P : SSet.{u})} {p : K ⟶ X}
    (hq : q ≫ (edgeSubcomplex X P).ι = p) :
    Mono (altSlice.postcomp (edgeSubcomplex X P).ι hq) := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun n => (mono_iff_injective _).2 fun s t h => ?_
  exact altSlice.obj_ext ((cancel_mono (edgeSubcomplex X P).ι).1 (congrArg (fun x => x.1.1) h))
    ((cancel_mono (edgeSubcomplex X P).ι).1 (congrArg (fun x => x.1.2) h))

end InfinityCat.BarRealization
