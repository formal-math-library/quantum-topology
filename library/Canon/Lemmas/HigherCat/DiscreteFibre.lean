import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.HomotopyPullback

/-!
# Homotopy fibres of maps out of discrete simplicial sets

Let `F` be a map from the discrete simplicial set on a type `A` to a simplicial set `Z` with
only constant paths, and let `g : Δ[0] ⟶ Z` pick a vertex of `Z`. The homotopy fibre product of
`F` and `g` is then isomorphic to the discrete simplicial set on the fibre of `F` over that
vertex: the elements of `A` that `F` sends to it. A map of such cospans induces a weak homotopy
equivalence of homotopy fibres exactly when it induces a bijection of fibres.

This computes the spaces of arrows and of composition witnesses of a simplicial space with
discrete levels.

## Main definitions and results

* `HigherCat.discreteFibre F g`: the fibre, a subtype of `A`.
* `HigherCat.discreteFibreIso hZ F g : hoPullback F g ≅ discrete.obj (discreteFibre F g)`.
* `HigherCat.discreteFibre.vertexEquiv`: the vertices of the homotopy fibre are the elements of
  the fibre.
* `HigherCat.isWeakEquivalence_hoPullback_map_discrete_iff`: the criterion for maps.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {A A' : Type u} {K Z Z' : SSet.{u}}

/-- The vertex of the point `Δ[0]`. -/
abbrev pointVertex : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  SSet.stdSimplex.obj₀Equiv.symm 0

/-- The point `Δ[0]` has only one vertex. -/
theorem eq_pointVertex (v : (Δ[0] : SSet.{u}) _⦋0⦌) : v = pointVertex :=
  SSet.stdSimplex.obj₀Equiv.injective (@Subsingleton.elim (Fin 1) _ _ _)

/-- Two maps out of a discrete simplicial set that agree on vertices are equal. -/
theorem discrete_source_hom_ext {φ ψ : discrete.obj A ⟶ Z}
    (h : ∀ a : A, φ.app (op ⦋0⦌) a = ψ.app (op ⦋0⦌) a) : φ = ψ := by
  ext n a
  induction n using Opposite.rec with | _ n
  have hφ := NatTrans.naturality_apply φ (SimplexCategory.const n ⦋0⦌ 0).op a
  have hψ := NatTrans.naturality_apply ψ (SimplexCategory.const n ⦋0⦌ 0).op a
  exact hφ.trans ((congrArg _ (h a)).trans hψ.symm)

/-- The value on vertices of the map into a discrete simplicial set that corresponds to a
function on connected components. -/
theorem discreteHomEquiv_symm_app {S : Type u} (c : SSet.π₀ K → S) (x : K _⦋0⦌) :
    (discreteHomEquiv.symm c).app (op ⦋0⦌) x = c (SSet.π₀.mk x) := by
  have h := discreteHomEquiv_mk (discreteHomEquiv.symm c) x
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- The fibre of a map `F` from a discrete simplicial set on `A` over the vertex picked by a map
`g` from the point: the elements of `A` whose image under `F` is that vertex. -/
abbrev discreteFibre (F : discrete.obj A ⟶ Z) (g : Δ[0] ⟶ Z) : Type u :=
  {a : A // F.app (op ⦋0⦌) a = g.app (op ⦋0⦌) pointVertex}

namespace discreteFibre

variable (F : discrete.obj A ⟶ Z) (g : Δ[0] ⟶ Z)

/-- The inclusion of the discrete simplicial set on the fibre into the homotopy fibre, by
constant paths. -/
noncomputable def incl : discrete.obj (discreteFibre F g) ⟶ hoPullback F g :=
  hoPullback.lift (a := discrete.map (↾(Subtype.val : discreteFibre F g → A)))
    (b := SSet.const pointVertex) (discrete_source_hom_ext fun s => by
      refine s.property.trans (congrArg (g.app (op ⦋0⦌)) ?_)
      exact (eq_pointVertex _).symm)

variable {F g}

/-- The first component of a vertex of the homotopy fibre lies in the fibre, when the base has
only constant paths. -/
theorem fst_mem (hZ : HasConstantPaths Z) (p : (hoPullback F g) _⦋0⦌) :
    F.app (op ⦋0⦌) ((hoPullback.fst F g).app (op ⦋0⦌) p) = g.app (op ⦋0⦌) pointVertex := by
  have h := congrArg (fun φ : hoPullback F g ⟶ Z => φ.app (op ⦋0⦌) p)
    (hZ.hoPullback_condition F g)
  exact h.trans (congrArg (g.app (op ⦋0⦌)) (eq_pointVertex _))

variable (F g)

/-- The projection of the homotopy fibre onto the discrete simplicial set on the fibre, when
the base has only constant paths: a vertex goes to its first component. -/
noncomputable def proj (hZ : HasConstantPaths Z) :
    hoPullback F g ⟶ discrete.obj (discreteFibre F g) :=
  discreteHomEquiv.symm (SSet.π₀.lift
    (fun p => (⟨(hoPullback.fst F g).app (op ⦋0⦌) p, fst_mem hZ p⟩ : discreteFibre F g))
    (fun _ _ e => Subtype.ext (discrete_app_edge (hoPullback.fst F g) e)))

/-- The projection onto the fibre sends a vertex to its first component. -/
theorem proj_app_val (hZ : HasConstantPaths Z) (p : (hoPullback F g) _⦋0⦌) :
    ((proj F g hZ).app (op ⦋0⦌) p).val = (hoPullback.fst F g).app (op ⦋0⦌) p := by
  unfold proj
  rw [discreteHomEquiv_symm_app]
  rfl

/-- The projection onto the fibre followed by the inclusion of the fibre in `A` is the first
projection of the homotopy fibre. -/
theorem proj_comp_val (hZ : HasConstantPaths Z) :
    proj F g hZ ≫ discrete.map (↾(Subtype.val : discreteFibre F g → A)) =
      hoPullback.fst F g :=
  discrete_hom_ext fun p => proj_app_val F g hZ p

/-- The first component of the image of an element of the fibre in the homotopy fibre is that
element. -/
theorem incl_comp_fst :
    incl F g ≫ hoPullback.fst F g = discrete.map (↾(Subtype.val : discreteFibre F g → A)) :=
  hoPullback.lift_fst _

end discreteFibre

/-- The homotopy fibre of a map out of a discrete simplicial set, over a vertex of a base with
only constant paths, is isomorphic to the discrete simplicial set on the fibre. -/
noncomputable def discreteFibreIso (hZ : HasConstantPaths Z) (F : discrete.obj A ⟶ Z)
    (g : Δ[0] ⟶ Z) : hoPullback F g ≅ discrete.obj (discreteFibre F g) where
  hom := discreteFibre.proj F g hZ
  inv := discreteFibre.incl F g
  hom_inv_id := by
    apply hoPullback.hom_ext
    · rw [Category.assoc, discreteFibre.incl_comp_fst, discreteFibre.proj_comp_val,
        Category.id_comp]
    · exact SSet.stdSimplex.ext₀
    · rw [Category.assoc, Category.id_comp]
      refine (congrArg (discreteFibre.proj F g hZ ≫ ·) (hoPullback.lift_path _)).trans ?_
      rw [← Category.assoc, discreteFibre.proj_comp_val, ← Category.assoc,
        hoPullback.condition₀, Category.assoc, hZ.ev_comp_const, Category.comp_id]
  inv_hom_id := by
    apply discrete_hom_ext
    intro s
    apply Subtype.ext
    refine (discreteFibre.proj_app_val F g hZ _).trans ?_
    exact congrArg (fun φ : discrete.obj (discreteFibre F g) ⟶ discrete.obj A =>
      φ.app (op ⦋0⦌) s) (discreteFibre.incl_comp_fst F g)

namespace discreteFibre

variable (hZ : HasConstantPaths Z) (F : discrete.obj A ⟶ Z) (g : Δ[0] ⟶ Z)

/-- The vertices of the homotopy fibre of a map out of a discrete simplicial set, over a base
with only constant paths, are the elements of the fibre: a vertex corresponds to its first
component. -/
noncomputable def vertexEquiv : (hoPullback F g) _⦋0⦌ ≃ discreteFibre F g where
  toFun p := (discreteFibreIso hZ F g).hom.app (op ⦋0⦌) p
  invFun s := (discreteFibreIso hZ F g).inv.app (op ⦋0⦌) s
  left_inv p := congrArg (fun φ : hoPullback F g ⟶ hoPullback F g => φ.app (op ⦋0⦌) p)
    (discreteFibreIso hZ F g).hom_inv_id
  right_inv s := congrArg
    (fun φ : discrete.obj (discreteFibre F g) ⟶ discrete.obj (discreteFibre F g) =>
      φ.app (op ⦋0⦌) s) (discreteFibreIso hZ F g).inv_hom_id

/-- The element of the fibre attached to a vertex of the homotopy fibre is its first
component. -/
theorem vertexEquiv_val (p : (hoPullback F g) _⦋0⦌) :
    (vertexEquiv hZ F g p).val = (hoPullback.fst F g).app (op ⦋0⦌) p :=
  proj_app_val F g hZ p

/-- The first component of the vertex of the homotopy fibre attached to an element of the
fibre is that element. -/
theorem fst_vertexEquiv_symm (s : discreteFibre F g) :
    (hoPullback.fst F g).app (op ⦋0⦌) ((vertexEquiv hZ F g).symm s) = s.val := by
  rw [← vertexEquiv_val hZ F g, Equiv.apply_symm_apply]

include hZ in
/-- Two vertices of the homotopy fibre lie in the same connected component exactly when their
first components are equal. -/
theorem π₀_mk_eq_iff (p q : (hoPullback F g) _⦋0⦌) :
    SSet.π₀.mk p = SSet.π₀.mk q ↔
      (hoPullback.fst F g).app (op ⦋0⦌) p = (hoPullback.fst F g).app (op ⦋0⦌) q := by
  constructor
  · intro h
    have h' := congrArg (discreteHomEquiv (hoPullback.fst F g)) h
    rwa [discreteHomEquiv_mk, discreteHomEquiv_mk] at h'
  · intro h
    have e : vertexEquiv hZ F g p = vertexEquiv hZ F g q :=
      Subtype.ext ((vertexEquiv_val hZ F g p).trans (h.trans (vertexEquiv_val hZ F g q).symm))
    rw [(vertexEquiv hZ F g).injective e]

end discreteFibre

section maps

variable (hZ : HasConstantPaths Z) (hZ' : HasConstantPaths Z') {F : discrete.obj A ⟶ Z}
  {g : Δ[0] ⟶ Z} {F' : discrete.obj A' ⟶ Z'} {g' : Δ[0] ⟶ Z'} (α : A → A') (c : Z ⟶ Z')
  (h₁ : F ≫ c = discrete.map (↾α) ≫ F') (h₂ : g ≫ c = 𝟙 Δ[0] ≫ g')

include h₁ h₂ in
/-- A map of cospans sends the fibre into the fibre. -/
theorem discreteFibre.map_mem (s : discreteFibre F g) :
    F'.app (op ⦋0⦌) (α s.val) = g'.app (op ⦋0⦌) pointVertex := by
  have e₁ := congrArg (fun φ : discrete.obj A ⟶ Z' => φ.app (op ⦋0⦌) s.val) h₁
  have e₂ := congrArg (fun φ : Δ[0] ⟶ Z' => φ.app (op ⦋0⦌) pointVertex) h₂
  exact e₁.symm.trans ((congrArg (c.app (op ⦋0⦌)) s.property).trans e₂)

/-- The function between fibres induced by a map of cospans. -/
def discreteFibre.map (s : discreteFibre F g) : discreteFibre F' g' :=
  ⟨α s.val, discreteFibre.map_mem α c h₁ h₂ s⟩

/-- Under the isomorphisms with the discrete simplicial sets on the fibres, the map of homotopy
fibres induced by a map of cospans is the map induced by the function between the fibres. -/
theorem hoPullback_map_comp_discreteFibreIso :
    hoPullback.map (discrete.map (↾α)) (𝟙 Δ[0]) c h₁ h₂ ≫ (discreteFibreIso hZ' F' g').hom =
      (discreteFibreIso hZ F g).hom ≫ discrete.map (↾(discreteFibre.map α c h₁ h₂)) := by
  apply discrete_hom_ext
  intro p
  apply Subtype.ext
  refine (discreteFibre.proj_app_val F' g' hZ' _).trans ?_
  have e := congrArg (fun φ : hoPullback F g ⟶ discrete.obj A' => φ.app (op ⦋0⦌) p)
    (hoPullback.map_fst (discrete.map (↾α)) (𝟙 Δ[0]) c h₁ h₂)
  refine e.trans ?_
  exact congrArg α (discreteFibre.proj_app_val F g hZ p).symm

include hZ hZ' in
/-- A map of cospans out of discrete simplicial sets, over bases with only constant paths,
induces a weak homotopy equivalence of homotopy fibres exactly when the induced function between
the fibres is bijective. -/
theorem isWeakEquivalence_hoPullback_map_discrete_iff :
    IsWeakEquivalence (hoPullback.map (discrete.map (↾α)) (𝟙 Δ[0]) c h₁ h₂) ↔
      Function.Bijective (discreteFibre.map α c h₁ h₂) := by
  rw [← isWeakEquivalence_discrete_map_iff]
  have e := hoPullback_map_comp_discreteFibreIso hZ hZ' α c h₁ h₂
  constructor
  · intro h
    have h' : IsWeakEquivalence ((discreteFibreIso hZ F g).hom ≫
        discrete.map (↾(discreteFibre.map α c h₁ h₂))) := by
      rw [← e]
      exact h.comp (isWeakEquivalence_of_isIso _)
    exact IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso _) h'
  · intro h
    have h' : IsWeakEquivalence (hoPullback.map (discrete.map (↾α)) (𝟙 Δ[0]) c h₁ h₂ ≫
        (discreteFibreIso hZ' F' g').hom) := by
      rw [e]
      exact (isWeakEquivalence_of_isIso _).comp h
    exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) h'

end maps

end HigherCat
