/-
The vectors at all vertices of a fixed map as one orbibundle.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Stabilizer
import Canon.Lemmas.GromovWitten.Orbibundle.ProductEuler
import Canon.Lemmas.GromovWitten.Orbibundle.ProductStabilizer
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.GraphDomain
import Canon.Lemmas.GromovWitten.VirtualClass.SidesChart

/-!
# The vectors at all vertices

Curve bundles at the vertices of a fixed map give one orbibundle over the product of the moduli
spaces of the curves at all vertices.  The torus acts on the vectors at the vertices over `0`, and
by the inverse on those at the vertices over `∞`.

## Main definitions

* `GromovWitten.CurveBundle.sides`, `GromovWitten.CurveBundle.sidesAction`: the orbibundle.
* `GromovWitten.CurveBundle.sidesTotal`: its vectors are the families of vectors.
-/

open Set StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

/-- The small copies of the moduli spaces at the vertices have no other points. -/
theorem VertexChart.surjective_toSmallSides {a b : ℕ} (g n : Fin a ⊕ Fin b → ℕ) :
    Function.Surjective (toSmallSides g n) := fun c =>
  ⟨fun v => (toSmallModuli _ _).symm (v.rec c.1 c.2),
    Prod.ext (funext fun _ => (toSmallModuli _ _).apply_symm_apply _)
      (funext fun _ => (toSmallModuli _ _).apply_symm_apply _)⟩

namespace CurveBundle

section

variable {g n : ℕ} {ι : Type} [Fintype ι] {w : ι → ℕ} (V : CurveBundle g n w) (hw : ∀ i, 0 < w i)
  (hg : 2 < 2 * g + n)

/-- The vectors as those of the orbibundle over the small copy of the moduli space, with the same
automorphisms. -/
def smallTotal : V.Total ≃ₜ (V.small hw hg).Total :=
  (V.reindexHomeomorph (Fintype.equivFin ι).symm).trans
    ((V.reindex (Fintype.equivFin ι).symm).smallHomeomorph (fun _ => hw _) hg)

theorem proj_smallTotal (x : V.Total) :
    (V.small hw hg).proj (V.smallTotal hw hg x) = toSmallModuli g n x.proj := by
  obtain ⟨C, v, rfl⟩ := x.exists_mk
  exact (V.reindex _).proj_smallHomeomorph _ hg _

theorem scale_smallTotal (t : ℂ) (x : V.Total) :
    (V.small hw hg).scale t (V.smallTotal hw hg x) = V.smallTotal hw hg (t • x) := by
  obtain ⟨C, v, rfl⟩ := x.exists_mk
  exact (V.reindex _).scale_smallHomeomorph _ hg t _

theorem smallTotal_mem_range_zero {x : V.Total} :
    V.smallTotal hw hg x ∈ range (V.small hw hg).zero ↔ x ∈ range V.zeroSection := by
  obtain ⟨C, v, rfl⟩ := x.exists_mk
  exact ((V.reindex _).smallHomeomorph_mem_range_zero _ hg _).trans
    ((Total.mk_mem_range_zeroSection (V := V.reindex _)).trans Total.mk_mem_range_zeroSection.symm)

/-- The number of automorphisms of a vector stays the same. -/
theorem stabilizerCard_smallTotal (x : V.Total) :
    (V.small hw hg).stabilizerCard (V.smallTotal hw hg x) = x.stabilizerCard := by
  obtain ⟨C, v, rfl⟩ := x.exists_mk
  exact (Orbibundle.stabilizerCard_mapHomeomorph ..).trans
    ((V.reindex (Fintype.equivFin ι).symm).stabilizerCard_orbibundle (fun _ => hw _) hg _)

end

variable {a b : ℕ} {g n : Fin a ⊕ Fin b → ℕ} {ι : Fin a ⊕ Fin b → Type} [∀ v, Fintype (ι v)]
  {w : ∀ v, ι v → ℕ} (V : ∀ v, CurveBundle (g v) (n v) (w v)) (hw : ∀ v i, 0 < w v i)
  (hg : ∀ v, 2 < 2 * g v + n v)

/-- **The vectors at all vertices**, those over `0` and those over `∞`. -/
abbrev sides :=
  (Orbibundle.pi fun i => (V (.inl i)).small (hw _) (hg _)).prod
    (Orbibundle.pi fun i => (V (.inr i)).small (hw _) (hg _))

/-- The torus acts on the vectors over `0`, and by the inverse on those over `∞`. -/
abbrev sidesAction : (sides V hw hg).LinearAction :=
  Orbibundle.inverseAction _ _

/-- The vectors of this orbibundle are the families of vectors. -/
def sidesTotal : (∀ v, (V v).Total) ≃ₜ (sides V hw hg).Total :=
  (Homeomorph.piCongrRight fun v => (V v).smallTotal (hw v) (hg v)).trans
    (Homeomorph.sumPiEquivProdPi _ _ _)

theorem proj_sidesTotal (x : ∀ v, (V v).Total) : (sides V hw hg).proj (sidesTotal V hw hg x) =
    VertexChart.toSmallSides g n fun v => (x v).proj :=
  Prod.ext (funext fun _ => (V _).proj_smallTotal (hw _) (hg _) _)
    (funext fun _ => (V _).proj_smallTotal (hw _) (hg _) _)

theorem sidesAction_sidesTotal (t : ℂˣ) (x : ∀ v, (V v).Total) :
    (sidesAction V hw hg).act t (sidesTotal V hw hg x) =
      sidesTotal V hw hg fun v => (FixedMaps.vertexScalar t v : ℂ) • x v := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact (V _).scale_smallTotal _ _ _ _
  · refine ((V _).scale_smallTotal _ _ _ _).trans ?_
    rw [zpow_neg_one]
    rfl

theorem sidesTotal_mem_range_zero {x : ∀ v, (V v).Total} :
    sidesTotal V hw hg x ∈ range (sides V hw hg).zero ↔ ∀ v, x v ∈ range (V v).zeroSection := by
  simp only [← (V _).smallTotal_mem_range_zero (hw _) (hg _)]
  constructor
  · rintro ⟨c, hc⟩ (i | i)
    · exact ⟨c.1 i, congrFun (congrArg Prod.fst hc) i⟩
    · exact ⟨c.2 i, congrFun (congrArg Prod.snd hc) i⟩
  · intro h
    choose c hc using h
    exact ⟨(fun i => c (.inl i), fun i => c (.inr i)),
      Prod.ext (funext fun i => hc (.inl i)) (funext fun i => hc (.inr i))⟩

/-- The zero vectors. -/
theorem zero_toSmallSides (x : ∀ v, StableNodalCurve.Moduli (g v) (n v)) :
    (sides V hw hg).zero (VertexChart.toSmallSides g n x) =
      sidesTotal V hw hg fun v => (V v).zeroSection (x v) := by
  rw [← Orbibundle.zero_proj_of_mem ((sidesTotal_mem_range_zero V hw hg).2 fun v =>
    mem_range_self (x v)), proj_sidesTotal]
  refine congrArg (fun x => (sides V hw hg).zero (VertexChart.toSmallSides g n x))
    (funext fun v => ?_)
  obtain ⟨C, hC⟩ := Quot.exists_rep (x v)
  rw [← hC]
  rfl

/-- The number of automorphisms of a family of vectors. -/
theorem stabilizerCard_sidesTotal (x : ∀ v, (V v).Total) :
    (sides V hw hg).stabilizerCard (sidesTotal V hw hg x) = ∏ v, (x v).stabilizerCard := by
  rw [Orbibundle.stabilizerCard_prod, Orbibundle.stabilizerCard_pi, Orbibundle.stabilizerCard_pi,
    Fintype.prod_sum_type]
  exact congrArg₂ _ (Finset.prod_congr rfl fun i _ => (V _).stabilizerCard_smallTotal _ _ _)
    (Finset.prod_congr rfl fun i _ => (V _).stabilizerCard_smallTotal _ _ _)

end CurveBundle

end GromovWitten
