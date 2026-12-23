/-
Pictures of drawn links, and the map of the product cobordism.
-/
import Canon.FoamCategories.Lasagna.LinkKhR
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# Pictures of a drawn link

A drawn link is a picture of its own link, with the product cobordism as track.  For every link the
identity of its homology is a map of the product cobordism.

## Main results

* `FoamCat.exists_linkPicture`: the link of a drawn link has a picture.
* `FoamCat.LinkKhR.map_eval_eq`: movies between pictures carry the values of a class to one another.
* `FoamCat.LinkKhR.ext_eval`: a class is fixed by its values.
* `FoamCat.isKhRMap_cylinder`: the identity is a map of the product cobordism.
-/

open GlFoam Knot
open scoped Manifold ContDiff DirectSum

namespace FoamCat

variable {n n' : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}

/-- Isotopy of link cobordisms relative to the boundary is transitive. -/
theorem isotopicB_trans {S S' S'' : LinkCobordism L L'} (h : S.IsotopicB S')
    (h' : S'.IsotopicB S'') : S.IsotopicB S'' := by
  obtain ⟨ψ, hψ, h0, hfix, him, hch⟩ := h
  obtain ⟨χ, hχ, h0', hfix', him', hch'⟩ := h'
  refine ⟨fun u => (ψ u).trans (χ u), hχ.comp (contDiff_fst.prodMk hψ),
    fun p => (congrArg (χ 0) (h0 p)).trans (h0' p),
    fun u p hp => (congrArg (χ u) (hfix u p hp)).trans (hfix' u p hp), ?_,
    fun V φ hφ => hch' V _ (hch V φ hφ)⟩
  rw [← him', ← him, Set.image_image]
  rfl

/-- A drawn link is a picture of its link: the product cobordism is the track of the isotopy that
does not move. -/
theorem exists_linkPicture (X : DrawnLink) :
    ∃ P : LinkPicture X.link, P.target = X :=
  ⟨⟨X, LinkCobordism.cylinder X.link, X.link, X.link, Link.Isotopy.refl X.link,
    ⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl⟩, rfl⟩

variable (N : ℕ) (k : Type) [CommRing k]

namespace LinkKhR

variable {N k}

/-- The value of a class of one bidegree. -/
theorem eval_lof {p : ℤ × ℤ} (v : ↥(family N k L p)) (P : LinkPicture L) :
    eval P (DirectSum.lof k (ℤ × ℤ) (fun r => ↥(family N k L r)) p v) =
      KhR.of N k P.target.diagram p.1 p.2 (v.1 P) := by
  classical
  unfold eval
  exact DirectSum.toModule_lof (M := fun r => ↥(family N k L r)) k p v

/-- What holds at the classes of one bidegree and is additive holds everywhere. -/
theorem induction_on {C : LinkKhR N k L → Prop} (x : LinkKhR N k L) (zero : C 0)
    (lof : ∀ p v, C (DirectSum.lof k (ℤ × ℤ) (fun r => ↥(family N k L r)) p v))
    (add : ∀ a b, C a → C b → C (a + b)) : C x := by
  classical
  exact DirectSum.induction_on x zero
    (fun p v => by rw [← DirectSum.lof_eq_of k]; exact lof p v) add

/-- The component of a value in a bidegree is the value of that component. -/
theorem component_eval (x : LinkKhR N k L) (P : LinkPicture L) (p : ℤ × ℤ) :
    KhR.proj N k P.target.diagram p.1 p.2 (eval P x) =
      (DirectSum.component k (ℤ × ℤ) (fun r => ↥(family N k L r)) p x).1 P := by
  classical
  induction x using induction_on with
  | zero =>
    rw [map_zero, map_zero]
    exact (congrArg (fun y : ↥(family N k L p) => y.1 P)
      (DirectSum.component k (ℤ × ℤ) (fun r => ↥(family N k L r)) p).map_zero).symm
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb]
    exact (congrArg (fun y : ↥(family N k L p) => y.1 P)
      ((DirectSum.component k (ℤ × ℤ) (fun r => ↥(family N k L r)) p).map_add a b)).symm
  | lof r v =>
    rw [eval_lof]
    by_cases h : r = p
    · subst h
      rw [KhR.proj_of_self]
      exact (congrArg (fun y : ↥(family N k L r) => y.1 P)
        (DirectSum.component.lof_self k (M := fun r => ↥(family N k L r)) r v)).symm
    · rw [KhR.proj_of_ne h]
      exact (congrArg (fun y : ↥(family N k L p) => y.1 P)
        ((DirectSum.component.of k (M := fun r => ↥(family N k L r)) p r v).trans
          (dif_neg h))).symm

/-- A class is fixed by its values. -/
theorem ext_eval {x y : LinkKhR N k L} (h : ∀ P : LinkPicture L, eval P x = eval P y) : x = y :=
  DirectSum.ext_component k fun p => Subtype.ext (funext fun P => by
    rw [← component_eval, ← component_eval, h P])

/-- A movie presenting the cobordism between two pictures carries the value at the first to the
value at the second. -/
theorem map_eval_eq (x : LinkKhR N k L) {P Q : LinkPicture L}
    {S : LinkCobordism P.target.link Q.target.link}
    {f : KhR N k P.target.diagram →ₗ[k] KhR N k Q.target.diagram}
    (hf : IsMovieMap N k P.target Q.target S f) (h : (P.track.stack S).IsotopicB Q.track) :
    f (eval P x) = eval Q x := by
  induction x using induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | lof r v =>
    rw [eval_lof, eval_lof]
    exact v.2 P Q S f hf h

end LinkKhR

/-- The identity is a map of the product cobordism of a link. -/
theorem isKhRMap_cylinder :
    IsKhRMap N k (LinkCobordism.cylinder L) (LinearMap.id : LinkKhR N k L →ₗ[k] LinkKhR N k L) :=
  fun x _ Q _ _ hf h => LinkKhR.map_eval_eq x hf
    (isotopicB_trans h (LinkCobordism.isotopic_cylinder_stack Q.track).symm)

end FoamCat
