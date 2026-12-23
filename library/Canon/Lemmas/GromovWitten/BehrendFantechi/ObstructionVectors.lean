/-
The obstructions of the stable maps in the chart of the residues.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.GraphFibres
import Canon.Lemmas.GromovWitten.BehrendFantechi.VertexVectors
import Canon.Lemmas.GromovWitten.FixedMaps.NormalFibres

/-!
# The obstructions in the chart of the residues

The obstructions in the chart of the residues at a fixed stable map `f` from a curve `C` to the
sphere are linear forms on the regular differentials of the curves at the vertices.  They are the
space `H¹(C, f^*T)`.

## Main definitions

* `GromovWitten.FixedMaps.vertexObstruction`: the isomorphism.

## Main results

* `GromovWitten.FixedMaps.vertexObstruction_apply`: its values on differentials.
* `GromovWitten.FixedMaps.bijective_vertexObstruction`
* `GromovWitten.FixedMaps.isHom_vertexObstruction`
-/

open Filter Function Topology RiemannSurface StableMappingClass.Moduli GromovWitten.TorusKnotBrane
open scoped Nat

noncomputable section

namespace GromovWitten.FixedMaps

open CurveBundle

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e}

/-- The linear forms on the regular differentials of the curves, without those at the vertices that
are points.  There are none. -/
private def restrictForms (C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ ![] v)) :
    (∀ v, Module.Dual ℂ (regularOneForms (C v).node)) →ₗ[ℂ]
      (tangentObstruction Γ ![] (d ! : ℕ)).fibre C where
  toFun o x := o x.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The obstructions at the vertices** as elements of `H¹(C, f^*T)`. -/
def vertexObstruction (D : AssembledMap Γ ![]) :
    (∀ v, Module.Dual ℂ (regularOneForms (D.part v).node)) →ₗ[ℂ]
      Module.Dual ℂ (lineForms D.map.curve.node D.map.toFun (-2)) :=
  (D.isAssembly.tangentEquiv (d ! : ℕ)).symm.toLinearMap ∘ₗ restrictForms D.part

private theorem tangentEquiv_vertexObstruction (D : AssembledMap Γ ![]) (o) :
    D.isAssembly.tangentEquiv (d ! : ℕ) (vertexObstruction D o) = restrictForms D.part o :=
  LinearEquiv.apply_symm_apply _ _

/-- **The values on differentials** are those of the differentials on the curves at the vertices. -/
theorem vertexObstruction_apply (D : AssembledMap Γ ![])
    (o : ∀ v, Module.Dual ℂ (regularOneForms (D.part v).node))
    (θ : lineForms D.map.curve.node D.map.toFun (-2)) :
    vertexObstruction D o θ = ∑ v : CurveVertex Γ ![], o v.1 (D.isAssembly.regularEquiv θ v) := by
  refine Eq.trans (b := LinearMap.lsum ℂ (fun v : CurveVertex Γ ![] => regularOneForms
    (D.part v.1).node) ℂ (fun v => o v.1) (D.isAssembly.regularEquiv θ)) rfl ?_
  simp

/-- The obstructions at the vertices **are the space** `H¹(C, f^*T)`. -/
theorem bijective_vertexObstruction (hd : 0 < d) (D : AssembledMap Γ ![]) :
    Bijective (vertexObstruction D) := by
  have h0 (v) (hv : IsPoint Γ ![] v) (C : StableNodalCurve (Γ.genus v) (numPoints Γ ![] v)) :
      Subsingleton (Module.Dual ℂ (regularOneForms C.node)) := by
    have := length_slots_pos (Γ := Γ) (v := v) hd
    have h : (Γ.genus v : ℕ) = 0 := by rw [IsPoint] at hv; omega
    exact @Injective.subsingleton _ _ _ (exists_frame (hodgeBundle _ _).dual C).choose.injective
      ⟨fun _ _ => funext fun i => (h ▸ i).elim0⟩
  have h1 : Bijective (restrictForms D.part) := by
    refine ⟨fun o o' ho => funext fun v => ?_, fun y => ?_⟩
    · by_cases hv : IsPoint Γ ![] v
      · exact (h0 v hv _).elim _ _
      · exact congrFun ho ⟨⟨v, hv⟩, ()⟩
    · classical
      exact ⟨fun v => if hv : IsPoint Γ ![] v then 0 else y ⟨⟨v, hv⟩, ()⟩,
        funext fun x => dif_neg x.1.2⟩
  exact (D.isAssembly.tangentEquiv (d ! : ℕ)).symm.bijective.comp h1

private theorem vertexObstruction_generator (D : AssembledMap Γ ![]) (o) :
    vertexObstruction D (fun v => (vertexFormAction Γ v).generator (D.part v) (o v)) =
      (NaturalRepresentation.obstructions Γ ![] (d ! : ℕ) (d ! : ℕ) 2).action D
        (vertexObstruction D o) := by
  refine (D.isAssembly.tangentEquiv (d ! : ℕ)).injective ((tangentEquiv_vertexObstruction ..).trans
    (Eq.trans ?_ (D.isAssembly.tangentEquiv_obstructionAction (D.isTorusField _)
      (D.isRotation _).eq_zero _).symm))
  rw [tangentEquiv_vertexObstruction]
  funext v
  refine (generator_dilation (l := d !) fun t => (hodgeBundle _ _).dual.dilate_eq_smul _ _ _).trans
    (congrArg (· • o v.1.1) ?_)
  change _ = frameWeight _ _ _ _
  rw [frameWeight]
  split_ifs <;> push_cast <;> ring

private theorem vertexObstruction_map {D D' : AssembledMap Γ ![]} (I : D.Iso D') (o) :
    vertexObstruction D' (fun v => (hodgeBundle _ _).dual.map (I.part v) (I.isNodalIso v) (o v)) =
      (NaturalRepresentation.obstructions Γ ![] (d ! : ℕ) (d ! : ℕ) 2).map I
        (vertexObstruction D o) := by
  refine (D'.isAssembly.tangentEquiv (d ! : ℕ)).injective ((tangentEquiv_vertexObstruction ..).trans
    (Eq.trans ?_ (D.isAssembly.map_tangentEquiv D'.isAssembly _ I.isIso I.isNodalIso I.domain_curve
      _)))
  rw [tangentEquiv_vertexObstruction]
  rfl

private theorem tendsTo_vertexObstruction {D : AssembledMap Γ ![]} {E : ℕ → AssembledMap Γ ![]}
    {h : ∀ v k, (D.part v).carrier → ((E k).part v).carrier}
    (h0 : ∀ v, IsNearLimit (D.part v) (fun k => (E k).part v) (h v))
    {o : ∀ k v, Module.Dual ℂ (regularOneForms ((E k).part v).node)}
    {o₀ : ∀ v, Module.Dual ℂ (regularOneForms (D.part v).node)}
    (ho : ∀ v, (hodgeBundle _ _).dual.TendsToVector (h v) (fun k => o k v) (o₀ v)) :
    TendsToObstruction h (fun k => vertexObstruction (E k) (o k)) (vertexObstruction D o₀) := by
  refine (tendsToObstruction_two_iff (d ! : ℕ) h0).2 ?_
  simp only [tangentEquiv_vertexObstruction]
  exact fun v => ho v.1.1

variable (Γ) in
/-- **The torus**, the isomorphisms of stable maps and converging maps are respected. -/
theorem isHom_vertexObstruction : (vertexVectors (vertexFormAction Γ)).IsHom
    (.obstructions Γ ![] (d ! : ℕ) (d ! : ℕ) 2) vertexObstruction :=
  ⟨vertexObstruction_generator, vertexObstruction_map, tendsTo_vertexObstruction⟩

end GromovWitten.FixedMaps
