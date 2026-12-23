import Canon.Lemmas.HigherFusion.Ribbon.Bundles.ConstantFamilies
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FromRegions
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Full

/-!
# Constructible bundles with given fibres over the vertices

The constructible bundles whose fibres over the vertices of the simplex are isomorphic to given
regions form a full part of the simplicial spaces of all constructible bundles.

## Main definitions

* `HigherFusion.ConstructibleBundle.HasFibres V`: the fibres over the vertices are isomorphic to
  regions with labels given by `V`.

## Main results

* `HigherFusion.ConstructibleBundle.HasFibres.exists_iso`
-/

open CategoryTheory HigherBord HigherCat Opposite Set Simplicial

noncomputable section

namespace HigherFusion

open ParameterSpace (cube simplex IsSmooth)
open Region (regions simplexMap isSmooth_simplexMap toVertexHom unzipMap_one)

variable {O : SSet.{0}} (V : O ⟶ regions) {P : ParameterSpace} {m n p q : ℕ}

/-- Any two fibres of a fibre bundle of framed manifolds with walls are isomorphic. -/
theorem FramedFamily.exists_iso_fibres [FiniteDimensional ℝ P.Vec] (W : FramedFamily P)
    (hW : W.IsManifold univ) (hB : W.IsFibreBundle univ) (s t : P.Point) :
    Nonempty ((W.pull fun _ : (simplex 0).Point => s).Iso (W.pull fun _ => t) univ) := by
  obtain ⟨Φ⟩ := W.exists_iso_constant hW hB s
  exact ⟨Φ.pull (q := fun _ : (simplex 0).Point => t) contDiff_const (fun _ h => hW.subset h)
    hW.subset⟩

namespace ConstructibleBundle

/-- The fibre over a vertex of the simplex, for one value of the parameters. -/
abbrev fibreAt (X : ConstructibleBundle P n) (s : P.Point) (j : Fin (n + 1)) :
    FramedFamily (simplex 0) :=
  (X.unzip j).pull fun _ => (s, 1)

/-- The fibres over a vertex of the simplex. -/
abbrev fibre (X : ConstructibleBundle P n) (j : Fin (n + 1)) : FramedFamily P :=
  (X.unzip j).pull fun s => (s, 1)

/-- The fibres over the vertices are isomorphic to regions with labels given by `V`. -/
def HasFibres (X : ConstructibleBundle P n) : Prop :=
  ∀ s j, ∃ l : O _⦋0⦌, Nonempty ((X.fibreAt s j).Iso (Region.family (V.app (op ⦋0⦌) l)) univ)

variable {V} {X : ConstructibleBundle P n}

/-- The fibres of a restriction along an operator of the simplex. -/
theorem fibreAt_reindex (θ : Fin (m + 1) →o Fin (n + 1)) (X : ConstructibleBundle P n) (s : P.Point)
    (j : Fin (m + 1)) : (X.reindex θ).fibreAt s j = X.fibreAt s (θ j) :=
  (FramedFamily.inter_pull (X.reindexFamily θ j) (g := fun _ => (s, 1))
    fun _ _ => ⟨zero_le_one, le_rfl⟩).trans (congrArg (fun u => (X.unzip (θ j)).pull
      fun _ : (simplex 0).Point => (s, u)) (unzipMap_one θ j))

/-- The fibres over the vertices are fibre bundles of manifolds over the parameters. -/
theorem isManifold_fibre (X : ConstructibleBundle P n) (j : Fin (n + 1)) :
    (X.fibre j).IsManifold univ ∧ (X.fibre j).IsFibreBundle univ := by
  have hg : IsSmooth (P := P) (Q := P.prod (cube j)) fun s => (s, 1) :=
    P.contDiff_vec_retract.prodMk contDiff_const
  exact ⟨(congrArg _ (eq_univ_of_forall fun _ _ => ⟨zero_le_one, le_rfl⟩)).mp
    ((X.isManifold j).pull hg), (congrArg _ (eq_univ_of_forall fun _ _ => ⟨zero_lt_one, le_rfl⟩)).mp
      ((X.isFibreBundle j).pull hg)⟩

/-- The isomorphism of the unzips of two bundles of a chain. -/
def Chain.unzipIso {a : ℕ} (c : Chain P a n) (d e : Fin (a + 1)) (j : Fin (n + 1)) :
    ((c.bundle d).unzip j).Iso ((c.bundle e).unzip j) (overCube P j) where
  hom := c.iso d e j
  homFrame := c.isoFrame d e j
  inv := c.iso e d j
  invFrame := c.isoFrame e d j
  isFramedMap_hom := c.isFramedMap d e j
  isFramedMap_inv := c.isFramedMap e d j
  hom_inv w hw _ := ⟨(c.trans d e d j w hw).1.trans (c.refl d j w hw).1, fun t =>
    ((c.trans d e d j w hw).2 t).trans ((c.refl d j w hw).2 t)⟩
  inv_hom w hw _ := ⟨(c.trans e d e j w hw).1.trans (c.refl e j w hw).1, fun t =>
    ((c.trans e d e j w hw).2 t).trans ((c.refl e j w hw).2 t)⟩

namespace HasFibres

/-- The condition is natural in the parameters. -/
theorem pull {Q : ParameterSpace} {X : ConstructibleBundle Q n} (hX : X.HasFibres V)
    {g : P.Point → Q.Point} (hg : IsSmooth g) : (X.pull g hg).HasFibres V :=
  fun s j => hX (g s) j

/-- The condition is natural in the simplex. -/
theorem reindex (hX : X.HasFibres V) (θ : Fin (m + 1) →o Fin (n + 1)) :
    (X.reindex θ).HasFibres V := fun s j =>
  fibreAt_reindex θ X s j ▸ hX s (θ j)

/-- The condition concerns the restrictions to the vertices. -/
theorem of_reindex (hX : ∀ v : Fin (n + 1), (X.reindex (toVertexHom v)).HasFibres V) :
    X.HasFibres V := fun s j =>
  fibreAt_reindex (toVertexHom j) X s 0 ▸ hX j s 0

variable [FiniteDimensional ℝ P.Vec]

/-- If the condition holds for one value of the parameters and for one bundle of a chain of
isomorphisms, then it holds for all of them. -/
theorem of_chain (hV : ∀ l : O _⦋0⦌, (Region.family (V.app (op ⦋0⦌) l)).IsManifold univ) {a : ℕ}
    {c : Chain P a n} {d : Fin (a + 1)} {t : P.Point} (h : ∀ j, ∃ l : O _⦋0⦌,
      Nonempty (((c.bundle d).fibreAt t j).Iso (Region.family (V.app (op ⦋0⦌) l)) univ))
    (e : Fin (a + 1)) : (c.bundle e).HasFibres V := fun s j => by
  obtain ⟨l, ⟨Φ⟩⟩ := h j
  obtain ⟨hW, hB⟩ := (c.bundle d).isManifold_fibre j
  obtain ⟨Ψ⟩ := FramedFamily.exists_iso_fibres _ hW hB s t
  have hs := fun (e : Fin (a + 1)) => ((c.bundle e).isManifold j).subset
  have Θ := ((c.unzipIso e d j).pull (q := fun _ : (simplex 0).Point => (s, 1)) contDiff_const
    (hs e) (hs d)).mono (D := univ) (fun _ _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ h => hs e h)
      fun _ h => hs d h
  exact ⟨l, ⟨(Θ.trans Ψ (fun _ h => hs e h) fun _ h => hs d h).trans Φ (fun _ h => hs e h)
    (hV l).subset⟩⟩

end HasFibres

/-- The families of the fibres over the vertices are isomorphic to regions with labels given by
`V`. -/
theorem HasFibres.exists_iso {X : ConstructibleBundle (simplex q) n} (hX : X.HasFibres V)
    (hV : ∀ L (l : O.obj L), (Region.family (V.app L l)).IsManifold univ) (j : Fin (n + 1)) :
    ∃ l : O _⦋q⦌, Nonempty ((X.fibre j).Iso (Region.family (V.app (op ⦋q⦌) l)) univ) := by
  obtain ⟨hW, hB⟩ := X.isManifold_fibre j
  let s : (simplex q).Point := (simplex q).retract 0
  obtain ⟨Ψ⟩ := (X.fibre j).exists_iso_constant hW hB s
  obtain ⟨l, ⟨e⟩⟩ := hX s j
  let c : ⦋q⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋q⦌ ⦋0⦌ 0
  have h : Region.pull (V.app (op ⦋0⦌) l) (simplexMap c.toOrderHom) =
    V.app (op ⦋q⦌) (O.map c.op l) := (ConcreteCategory.congr_hom (V.naturality c.op) l).symm
  refine ⟨O.map c.op l, ⟨Ψ.symm.trans ?_ hW.subset (hV _ _).subset⟩⟩
  exact h ▸ e.pull (isSmooth_simplexMap c.toOrderHom) (fun _ h => (X.isManifold j).subset h)
    (hV _ _).subset

/-- The fibres of the constructible bundle that regions give are these regions. -/
theorem fibre_toConstructible (b : Region.SimplexBundle P n)
    (h : ∀ j, (b.fibre j).IsBoundedManifold) (j : Fin (n + 1)) :
    (b.toConstructible h).fibre j = (b.fibre j).family := by
  have hU : ∀ x ∈ (b.fibre j).space, (x.1, x.2, 1) ∈ b.U j :=
    fun x hx => b.generic j (x.1, x.2, 1) hx fun _ => ⟨zero_lt_one, le_rfl⟩
  refine FramedFamily.ext rfl (heq_of_eq (Set.ext fun x => and_iff_left_of_imp (hU x)))
    (heq_of_eq (Set.ext fun x => and_iff_left_of_imp fun hx => hU x hx.1))
      (heq_of_eq (funext fun x => ?_))
  by_cases hx : x ∈ (b.fibre j).space
  · exact indicator_of_mem (hU x hx) _
  · exact (indicator_of_notMem (fun h => hx (b.subset j (x.1, x.2, 1) h).1) _).trans
      (indicator_of_notMem hx _).symm

/-- Bundles whose fibres are regions with labels given by `V` satisfy the condition. -/
theorem hasFibres_toConstructible (b : Region.SimplexBundle (simplex q) n)
    {l : Fin (n + 1) → O _⦋q⦌} (hb : ∀ j, b.fibre j = V.app (op ⦋q⦌) (l j))
    (h : ∀ j, (b.fibre j).IsBoundedManifold) : (b.toConstructible h).HasFibres V := fun s j => by
  let c : ⦋0⦌ ⟶ ⦋q⦌ := SimplexCategory.const ⦋0⦌ ⦋q⦌ 0
  let t : (simplex q).Point := simplexMap c.toOrderHom ((simplex 0).retract 0)
  have e : (b.toConstructible h).fibreAt s j = (b.fibre j).family.pull fun _ => s :=
    congrArg (fun W : FramedFamily (simplex q) => W.pull fun _ => s) (fibre_toConstructible b h j)
  have e' : (b.fibre j).family.pull (fun _ => t) =
      Region.family (V.app (op ⦋0⦌) (O.map c.op (l j))) := by
    have h₁ : (fun _ => t) = simplexMap c.toOrderHom := funext fun s =>
      congrArg (simplexMap c.toOrderHom) (Subsingleton.elim (α := ExtSimplex 0) _ s)
    have h₂ : Region.pull (V.app (op ⦋q⦌) (l j)) (simplexMap c.toOrderHom) =
      V.app (op ⦋0⦌) (O.map c.op (l j)) :=
        (ConcreteCategory.congr_hom (V.naturality c.op) (l j)).symm
    rw [h₁, hb, ← h₂]
    rfl
  obtain ⟨Ψ⟩ := FramedFamily.exists_iso_fibres _ (h j).isManifold (h j).isFibreBundle s t
  exact ⟨O.map c.op (l j), ⟨e ▸ e' ▸ Ψ⟩⟩

/-- The bundles with a property whose fibres over the vertices are isomorphic to regions with labels
given by `V`. -/
def StableProperty.withFibres (p : StableProperty) (V : O ⟶ regions) : StableProperty where
  holds X := p.holds X ∧ X.HasFibres V
  pull α _ h := ⟨p.pull α h.1, h.2.pull _⟩
  reindex θ _ h := ⟨p.reindex θ h.1, h.2.reindex θ⟩

end ConstructibleBundle

open ConstructibleBundle

variable {V} in
/-- The bundles with given fibres over the vertices are full. -/
theorem isFullyFaithfulAt_withFibres (p : StableProperty)
    (hV : ∀ L (l : O.obj L), (Region.family (V.app L l)).IsManifold univ) (N : SimplexCategoryᵒᵖ) :
    IsFullyFaithfulAt (Functor.whiskerRight (fullBundlesMap (p := p.withFibres V) (q := p)
      And.left) CobordismProgram.Bisimplicial.diag) N :=
  isFullyFaithfulAt_fullBundlesMap (p := p.withFibres V) (q := p) And.left
    (fun h hv => ⟨h, .of_reindex fun v => (hv v).2⟩)
      (fun _ hc _ _ h e => ⟨hc e, .of_chain (hV _) (fun j => h.2 ((simplex 0).retract 0) j) e⟩) N

end HigherFusion

end
