import Canon.Lemmas.GeometricCanonicalBasis.InverseImage.Unit
import Canon.Lemmas.GeometricCanonicalBasis.PointCover
import Canon.Lemmas.GeometricCanonicalBasis.PullbackExact

/-!
# Inverse images at geometric points

The inverse image of a sheaf at a geometric point `x` of a scheme `X` is the colimit of the sections
of the sheaf over the weakly étale neighbourhoods of `x`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {k : Type u} [Field k] [IsAlgClosed k]

set_option backward.isDefEq.respectTransparency false in
/-- Sections of a sheaf over a weakly étale neighbourhood `U` of a geometric point `x` have values
in the inverse image of the sheaf at `x`. Every element of the inverse image is such a value, and
the value of a section is zero if and only if the section is zero on a smaller neighbourhood. -/
theorem exists_germ (x : Spec (.of k) ⟶ X) (M : AdicSheaf ℓ X) :
    ∃ germ : ∀ (U : X.ProEt) (u : Spec (.of k) ⟶ U.left), u ≫ U.hom = x →
        (M.val.presheaf.obj (op U) ⟶
          ((AdicSheaf.pullback ℓ x).obj M).val.presheaf.obj (op (Scheme.ProEt.mk (𝟙 _)))),
      (∀ (U V : X.ProEt) u v hu hv (g : V ⟶ U), v ≫ g.left = u →
        M.val.presheaf.map g.op ≫ germ V v hv = germ U u hu) ∧
      (∀ s, ∃ U u hu t, germ U u hu t = s) ∧
      ∀ U u hu t, germ U u hu t = 0 → ∃ (V : X.ProEt) (v : Spec (.of k) ⟶ V.left) (g : V ⟶ U),
        v ≫ g.left = u ∧ M.val.presheaf.map g.op t = 0 := by
  let T : (Spec (.of k)).ProEt := Scheme.ProEt.mk (𝟙 _)
  have hT : Limits.IsTerminal T := MorphismProperty.Over.mkIdTerminal _ _
  let N := (AdicSheaf.pullback ℓ x).obj M
  let η : M.val.presheaf ⟶ (proEtBaseChange x).op ⋙ N.val.presheaf :=
    presheafHom ((AdicSheaf.pullbackPushforwardAdjunction ℓ x).unit.app M)
  have hη : IsLocalInverseImage (Scheme.ProEt.topology _) η :=
    isLocalInverseImage_unit (coefficientMap ℓ x) M
  have hc {U : X.ProEt} {u : Spec (.of k) ⟶ U.left} (hu : u ≫ U.hom = x) :
      u ≫ U.hom = T.hom ≫ x := hu.trans (Category.id_comp x).symm
  refine ⟨fun U u hu ↦ η.app (op U) ≫ N.val.presheaf.map (proEtLift x (W := T) u (hc hu)).op,
    fun U V u v hu hv g e ↦ ?_, fun s ↦ ?_, fun U u hu t h ↦ ?_⟩
  · have e : proEtLift x (W := T) v (hc hv) ≫ (proEtBaseChange x).map g =
        proEtLift x (W := T) u (hc hu) := by
      refine proEtBaseChange_hom_ext x ?_
      rw [comp_proEtBaseChange_map, proEtLift_fst, proEtLift_fst, e]
    refine (η.naturality_assoc g.op _).trans (congrArg (η.app (op U) ≫ ·) ?_)
    exact (N.val.presheaf.map_comp _ _).symm.trans (congrArg (N.val.presheaf.map ·.op) e)
  · obtain ⟨U, h, m, hm⟩ := Sieve.id_mem_iff_eq_top.2
      (eq_top_of_mem_topology hT (hη.liftSieve_mem (V := T) s))
    have e : proEtLift x (W := T) (h.left ≫ proEtBaseChangeFst x U)
        (comp_proEtBaseChangeFst_hom x h) = h := proEtBaseChange_hom_ext x (proEtLift_fst x _ _)
    refine ⟨U, h.left ≫ proEtBaseChangeFst x U,
      (comp_proEtBaseChangeFst_hom x h).trans (Category.id_comp x), m, ?_⟩
    exact (congrArg (fun i : T ⟶ (proEtBaseChange x).obj U ↦ N.val.presheaf.map i.op _) e).trans
      (hm.trans (ConcreteCategory.congr_hom (N.val.presheaf.map_id (op T)) s))
  · obtain ⟨V, g, v, hv, hg⟩ := Sieve.id_mem_iff_eq_top.2
      (eq_top_of_mem_topology hT (hη.zeroSieve_mem (V := T) _ t h))
    refine ⟨V, v.left ≫ proEtBaseChangeFst x V, g, ?_, hg⟩
    rw [← comp_proEtBaseChange_map, hv, Category.id_comp, proEtLift_fst]

end ComparisonTheorems.GeometricCanonicalBasis
