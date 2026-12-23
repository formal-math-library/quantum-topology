import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Corners
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Symmetric

/-!
# Schur classes of the strands of a web

The Schur functions of the Chern classes of the indices of a strand come from the strand, so they
give classes on the quotient stack of every web with the strand. They are natural. The strand may
also be a union of strands of one edge.

## Main definitions

* `WebsterWilliamson.Web.schurClass`: the Schur classes.

## Main results

* `WebsterWilliamson.Web.pull_schurClass`: they are natural.
* `WebsterWilliamson.Web.Hom.SplitsOff.pull_schurClass`: where the indices are split off, they are
  the Schur functions of their Chern classes.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology JacobiTrudi
open MvPolynomial (X)

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts

variable {N n l : ℕ} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

/-- Inverse images of classes of the Tate twists by a composition. -/
theorem QuotientStack.TwistClasses.pull_pull {S T U : QuotientStack k} {φ : Map S T}
    (hφ : φ.IsSmooth) {θ : Map T U} (hθ : θ.IsSmooth) {ψ : Map S U} (hψ : ψ.IsSmooth)
    (h : θ.comp φ = ψ) {d : ℕ} (z : TwistClasses F ℓ U d) :
    (z.pull @hθ).pull @hφ = z.pull @hψ :=
  funext fun b ↦ funext fun b' ↦ funext fun hb ↦
    extMap_extMap ℤ_[ℓ] _ (Classes.compIso F ℓ @hφ @hθ @hψ h).hom
      (Classes.map_constantIso_compIso @hφ @hθ @hψ h b)
      (Classes.map_constantIso_compIso @hφ @hθ @hψ h b') (z b b' hb)

namespace Web

instance : IsEmpty (strand n).Vertex :=
  inferInstanceAs (IsEmpty Empty)

variable [IsAlgClosed F]

/-- The Schur functions of the Chern classes of the indices come from the strand. -/
theorem exists_strandClass (hf : ((strand n).fromFlags.map k).IsSmooth) (b : Fin l → ℕ) :
    ∃ z : TwistClasses F ℓ ((strand n).stack k) (∑ i, b i),
      z.pull @hf = c.value (indexCharacter k) _ (jtDet (completeHom X) b) :=
  c.exists_pull_eq_value @hf _ _ fun m y ↦ exists_pull_eq_jtDet c @hf
    (fun _ _ hij _ hx ↦ eq_zero_of_mul_eq c hij (constantIso F @hf ℓ m) hx) b y

variable (n) in
/-- The Schur functions of the Chern classes of the indices of a strand. -/
def strandClass (b : Fin l → ℕ) : TwistClasses F ℓ ((strand n).stack k) (∑ i, b i) :=
  (exists_strandClass c (splitsOff_fromFlags_strand n).isSmooth b).choose

theorem pull_strandClass (hf : ((strand n).fromFlags.map k).IsSmooth) (b : Fin l → ℕ) :
    (strandClass n c b).pull @hf = c.value (indexCharacter k) _ (jtDet (completeHom X) b) :=
  (exists_strandClass c (splitsOff_fromFlags_strand n).isSmooth b).choose_spec

variable (W : Web N) {x : W.Edge} {e : Fin n ↪ Fin N} (he : W.IsUnion x e) (b : Fin l → ℕ)

/-- The Schur functions of the Chern classes of some strands of an edge. -/
def schurClass : TwistClasses F ℓ (W.stack k) (∑ i, b i) :=
  have h : (W.toCorner he (strand n) (fun _ _ _ _ ↦ rfl) k).IsSmooth :=
    W.isSmooth_toCorner he _ _ k
  (strandClass n c b).pull @h

variable {W} {W' : Web N} {f : W'.Hom W} (hf : (f.map k).IsSmooth)

/-- The Schur classes are natural. -/
theorem pull_schurClass (he' : W'.IsUnion (f.edge x) e) :
    (W.schurClass c he b).pull @hf = W'.schurClass c he' b :=
  TwistClasses.pull_pull @hf _ _ (toCorner_comp_map he _ f he' _) _

/-- Indices that are split off are a union of strands. -/
theorem isUnion_of_split {W : Web N} {y : W.Edge} {e : Fin n ↪ Fin N}
    (h : ∀ j q, W.edge y q = W.edge y (e j) → q = e j) : W.IsUnion y e :=
  fun i _ hq ↦ ⟨i, (h i _ hq.symm).symm⟩

variable {y : W.Edge} (h : ∀ j q, W.edge y q = W.edge y (e j) → q = e j)

/-- If the indices are split off, then the Schur classes are the Schur functions of their Chern
classes. -/
theorem schurClass_eq_value : W.schurClass c (isUnion_of_split h) b =
    c.value (fun j ↦ W.strandCharacter k y (e j) (h j)) _ (jtDet (completeHom X) b) := by
  have hV (z i j) (hij : W.edge y (e i) = W.edge y (e j)) :
      (strand n).flags.edge z i = (strand n).flags.edge z j :=
    e.injective (h j _ hij)
  have : IsEmpty (strand n).flags.Vertex := inferInstanceAs (IsEmpty Empty)
  have hs : ((strand n).fromFlags.map k).IsSmooth := (splitsOff_fromFlags_strand n).isSmooth
  have hβ : (W.toCorner (isUnion_of_split h) (strand n).flags hV k).IsSmooth :=
    W.isSmooth_toCorner _ _ _ k
  have hψ : (W.toCorner (isUnion_of_split h) (strand n) (fun _ _ _ _ ↦ rfl) k).IsSmooth :=
    W.isSmooth_toCorner _ _ _ k
  rw [schurClass, ← TwistClasses.pull_pull @hβ @hs @hψ (map_comp_toCorner ..), pull_strandClass]
  exact c.pull_value _ (Schur.isHomogeneous_jtDet _ b) @hβ fun j ↦ rfl

end Web

variable [IsAlgClosed F] {W W' : Web N} {x : W.Edge} {e : Fin n ↪ Fin N} (he : W.IsUnion x e)
  {f : W'.Hom W} (h : f.SplitsOff x (Set.range e)) (hf : (f.map k).IsSmooth) (b : Fin l → ℕ)

/-- Where the indices are split off, the Schur classes are the Schur functions of their Chern
classes. -/
theorem Web.Hom.SplitsOff.pull_schurClass : (W.schurClass c he b).pull @hf =
    c.value (fun j ↦ h.character k (Set.mem_range_self j)) _ (jtDet (completeHom X) b) :=
  (Web.pull_schurClass c he b @hf _).trans (Web.schurClass_eq_value c b fun j _ ↦
    h.eq_of_edge_eq (Set.mem_range_self j))

end WebsterWilliamson
