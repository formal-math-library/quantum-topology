/-
Scanning submanifolds along one axis, as a map of spaces, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.ManifoldSpace.Scan
import Canon.Lemmas.Links2.Proofs.ManifoldSpace.Squeeze
import Canon.Lemmas.Links2.Proofs.SimplicialSet.WeakEquivalence
import Canon.Published2.ManifoldSpace.Loops

/-!
# Scanning along one axis as a weak equivalence

The proofs about the cobordism category use that scanning submanifolds of `ℝ^N` along one axis is a
weak equivalence from a space of confined submanifolds to a loop space.  There the submanifolds are
bounded in the last coordinates, and officially they lie in `ℝ^k × (-1, 1)^(N - k)`.  The official
spaces of submanifolds and of their loops map to those of the proofs by weak equivalences, and these
maps carry the official scanning map to the one of the proofs.

## Main definitions

* `Published2.Links.ManifoldSpace.toConfined`, `Published2.Links.ManifoldSpace.toConfinedLoops`: the
  maps from the official spaces.

## Main results

* `Published2.Links.ManifoldSpace.isWeakEquivalence_toConfined`,
  `Published2.Links.ManifoldSpace.isWeakEquivalence_toConfinedLoops`: they are weak equivalences.
* `Published2.Links.ManifoldSpace.scanningMap_toConfinedLoops`: the scanning maps along one axis.
* `Published2.Links.ManifoldSpace.isWeakEquivalence_scanAxis_iff`: one of them is a weak equivalence
  exactly when the other is.
* `Published2.Links.ManifoldSpace.isScanWeakEquivalence_iff`: the statement about all axes.
-/

open CategoryTheory CobordismProgram CobordismProgram.Stages CobordismProgram.Submanifolds
open HigherBord Opposite Set Published2.FamilyLoops Published2.ManifoldSpace
open scoped unitInterval

noncomputable section

namespace Published2.Links.ManifoldSpace

variable {N : ℕ}

/-- The confined families of the proofs with members in `ℝ^k × (-1, 1)^(N - k)` are the official
ones. -/
theorem isMember_stripClass_iff {D : FieldKind (EuclideanSpace ℝ (Fin N))} {d k : ℕ} {P : Type}
    [TopologicalSpace P] (v : P → Member D) : (stripClass D d k k).IsMember v ↔
      IsFamily D d univ v ∧ ∀ s, ∀ z ∈ graph d (v s), ∀ i : Fin N, k ≤ i → |z.1 i| < 1 := by
  constructor
  · rintro ⟨⟨hv, -⟩, h⟩
    exact ⟨hv, fun s z hz => h s _ ((fst_image_graph hv s).le ⟨z, hz, rfl⟩)⟩
  · rintro ⟨hv, h⟩
    have h' : ∀ s, ∀ e ∈ carrier (v s), ∀ i : Fin N, k ≤ i → |e i| < 1 := by
      intro s e he
      obtain ⟨z, hz, rfl⟩ := (fst_image_graph hv s).ge he
      exact h s z hz
    exact ⟨⟨hv, fun _ _ => ⟨1, .of_forall fun s e he _ i hi => (h' s e he i hi).le⟩⟩, h'⟩

variable (D : FieldKind (EuclideanSpace ℝ (Fin N))) (d k : ℕ)

/-- The space of the submanifolds in `ℝ^k × (-1, 1)^(N - k)`, officially and in the proofs. -/
def stripIso : SimplexCategory.toTop₀.op ⋙
    (confined ⊤ d k (planeOf : ValuePlane D d → _)).toFunctor ≅ (stripClass D d k k).space :=
  Functor.isoWhiskerLeft SimplexCategory.toTop₀.op (familiesIso isMember_stripClass_iff).symm

theorem ofGraph_empty {D : FieldKind (EuclideanSpace ℝ (Fin N))} {d : ℕ} :
    ofGraph (∅ : Set (EuclideanSpace ℝ (Fin N) × ValuePlane D d)) = emptyMember D :=
  funext fun _ => dif_neg fun ⟨_, h⟩ => h.elim

/-- The map from the official space of submanifolds of `ℝ^k × (-1, 1)^(N - k)` to the space of
confined submanifolds of the proofs. -/
def toConfined : SimplexCategory.toTop₀.op ⋙
    (confined ⊤ d k (planeOf : ValuePlane D d → _)).toFunctor ⟶ confinedSpace D d k :=
  (stripIso D d k).hom ≫
    FamilyClass.inclHom (F := stripClass D d k k) (G := confinedClass D d k) fun _ hv => hv.1

/-- The official submanifolds form a space weakly equivalent to the one of the proofs. -/
theorem isWeakEquivalence_toConfined : Canon.IsWeakEquivalence (toConfined D d k) :=
  (Canon.IsWeakEquivalence.of_isIso _).comp (isWeakEquivalence_inclHom_stripClass D d le_rfl)

/-- The official `q`-fold loop space of the submanifolds in `ℝ^k × (-1, 1)^(N - k)`. -/
abbrev stripLoops (q : ℕ) : SSet :=
  loopSpace (confined ⊤ d k (planeOf : ValuePlane D d → _)) (fun _ _ h => h.elim) q

/-- The loops of submanifolds in `ℝ^k × (-1, 1)^(N - k)`, officially and in the proofs. -/
def stripLoopsIso (q : ℕ) :
    stripLoops D d k q ≅ ((stripClass D d k k).loops q (emptyMember D)).space :=
  NatIso.ofComponents (fun L => Equiv.toIso
    { toFun W := ⟨fun s t => ofGraph (W.family.1.member (s, t)),
        (isMember_stripClass_iff _).2 ⟨isFamily_ofGraph W.family.1.isStructuredFamily, fun p =>
          (graph_ofGraph W.family.1.isStructuredFamily p).symm ▸ W.family.2 p⟩, fun s t ht => by
            have h : W.family.1.member (s, t) = ∅ :=
              congrFun (congrArg (fun W => StructuredFamily.member W.1) W.restrict_boundary)
                (s, ⟨t, ht⟩)
            exact (congrArg ofGraph h).trans ofGraph_empty⟩
      invFun v :=
        { family := ⟨⟨fun p => graph d (v.1 p.1 p.2), isStructuredFamily_graph v.2.1.1.1⟩,
            ((isMember_stripClass_iff _).1 v.2.1).2⟩
          restrict_boundary := Subtype.ext (StructuredFamily.ext (funext fun p =>
            (congrArg (graph d) (v.2.2 p.1 p.2 p.2.2)).trans graph_emptyMember)) }
      left_inv W := LoopFamily.ext (Subtype.ext (StructuredFamily.ext
        (funext (graph_ofGraph W.family.1.isStructuredFamily))))
      right_inv v := Subtype.ext (funext fun s => funext fun t =>
        ofGraph_graph v.2.1.1.1 (s, t)) })
    fun _ => rfl

/-- The map from the official loop space of the submanifolds of `ℝ^k × (-1, 1)^(N - k)` to the loop
space of the confined submanifolds of the proofs. -/
def toConfinedLoops (q : ℕ) :
    stripLoops D d k q ⟶ ((confinedClass D d k).loops q (emptyMember D)).space :=
  (stripLoopsIso D d k q).hom ≫ FamilyClass.loopsHom (F := stripClass D d k k)
    (G := confinedClass D d k) q id rfl fun _ hv => hv.1

/-- The official loops of submanifolds form a space weakly equivalent to the one of the proofs. -/
theorem isWeakEquivalence_toConfinedLoops (q : ℕ) :
    Canon.IsWeakEquivalence (toConfinedLoops D d k q) :=
  (Canon.IsWeakEquivalence.of_isIso _).comp
    (FamilyClass.isWeakEquivalence_loopsHom (F := stripClass D d k k) (G := confinedClass D d k) id
      rfl (fun _ hv => hv.1)
      ⟨isMember_confinedClass_empty, fun _ _ h => by simp [carrier_emptyMember] at h⟩
      (isWeakEquivalence_inclHom_stripClass D d le_rfl) q)

section Loop

variable {M : Type} {F : FamilyClass M} {e : M}

theorem isMember_toLoop {P : Type} [TopologicalSpace P] {v : P → (Fin 1 → I) → M}
    (hv : (F.loops 1 e).IsMember v) : (F.loop e).IsMember fun x u => v x fun _ => u :=
  ⟨⟨F.comp hv.1 (⟨fun p => (p.1, fun _ => p.2), by fun_prop⟩ : C(P × I, P × (Fin 1 → I))),
    fun x => hv.2 x _ ⟨0, .inl rfl⟩⟩, fun x => hv.2 x _ ⟨0, .inr rfl⟩⟩

variable (F e) in
/-- The loops with one coordinate as closed paths. -/
def toLoop : (F.loops 1 e).space ⟶ (F.loop e).space :=
  (F.loops 1 e).pushHom (F.loop e) (fun γ u => γ fun _ => u) fun _ hv => isMember_toLoop hv

theorem isIso_toLoop : IsIso (toLoop F e) :=
  FamilyClass.isIso_pushHom _ (fun (γ : I → M) (t : Fin 1 → I) => γ (t 0))
    (fun _ hv => isMember_toLoop hv)
    (fun {P} _ _ hv => ⟨F.comp hv.1.1 (⟨fun p => (p.1, p.2 0), by fun_prop⟩ :
      C(P × (Fin 1 → I), P × I)), fun x t ⟨j, hj⟩ => by
        obtain rfl := Subsingleton.elim j 0
        rcases hj with h | h <;> simp only [Function.comp_apply, h]
        exacts [hv.1.2 x, hv.2 x]⟩)
    (fun v _ x => funext fun t => congrArg (v x) (funext fun j => by rw [Subsingleton.elim j 0]))
    fun _ _ _ => rfl

end Loop

/-- Scanning along one axis is the official translation along it. -/
theorem graph_scan_axis (i : Fin N) (μ : Member D) (u : I) :
    graph d (scan (axis i) u μ) = scanned (k := i) (m := 1) i.2 (graph d μ) fun _ => u := by
  ext z
  refine mem_graph_scan.trans ((mem_scanned_succ (k := 0) i.2).trans ?_).symm
  simp [scanned, displacement, Cube.boundary]

/-- The scanning map of the proofs along the axis `i`. -/
def scanAxis (i : Fin N) : confinedSpace D d i ⟶
    ((confinedClass D d (i + 1)).loop (emptyMember D)).space :=
  (confinedClass D d i).pushHom _ (fun μ u => scan (axis i) u μ)
    fun _ hv => ⟨⟨isMember_scan_confined i hv, fun _ => scan_zero _ _⟩, fun _ => scan_one _ _⟩

/-- The official scanning map along the axis `i`, as a map of simplicial sets. -/
def scanningMap (i : Fin N) : SimplexCategory.toTop₀.op ⋙
    (confined ⊤ d i (planeOf : ValuePlane D d → _)).toFunctor ⟶ stripLoops D d (i + 1) 1 :=
  Functor.whiskerLeft SimplexCategory.toTop₀.op (scanning ⊤ d i.2 planeOf)

/-- **The scanning maps along an axis agree**: the maps from the official spaces to those of the
proofs carry the official scanning map to the one of the proofs. -/
theorem scanningMap_toConfinedLoops (i : Fin N) :
    scanningMap D d i ≫ toConfinedLoops D d (i + 1) 1 ≫ toLoop _ _ =
      toConfined D d i ≫ scanAxis D d i := by
  ext L W
  refine Subtype.ext (funext fun s => funext fun u => ?_)
  have hW := isFamily_ofGraph W.1.isStructuredFamily
  change ofGraph (scanned _ (W.1.member s) fun _ => u) = scan (axis i) u (ofGraph (W.1.member s))
  have h := ofGraph_graph (isMember_scan_confined i
    ((isMember_stripClass_iff _).2 ⟨hW, fun p =>
      (graph_ofGraph W.1.isStructuredFamily p).symm ▸ W.2 p⟩).1).1 (s, u)
  rwa [graph_scan_axis, graph_ofGraph W.1.isStructuredFamily] at h

/-- Scanning along one axis is a weak equivalence in the proofs exactly when it is officially. -/
theorem isWeakEquivalence_scanAxis_iff (i : Fin N) :
    Canon.IsWeakEquivalence (scanAxis D d i) ↔ SSet.IsWeakEquivalence (scanningMap D d i) := by
  have := isIso_toLoop (F := confinedClass D d (i + 1)) (e := emptyMember D)
  rw [← SimplicialSet.isWeakEquivalence_iff,
    ← Canon.IsWeakEquivalence.comp_iff_right (isWeakEquivalence_toConfined D d i),
    ← scanningMap_toConfinedLoops]
  exact Canon.IsWeakEquivalence.comp_iff_left
    ((isWeakEquivalence_toConfinedLoops D d (i + 1) 1).comp (.of_isIso _))

/-- **Scanning is a weak equivalence along every axis from the first on**: the proofs say this of
their scanning maps, for submanifolds of `ℝ^N` with a tangential structure `θ`, exactly when it
holds for the official ones. -/
theorem isScanWeakEquivalence_iff {d : ℕ} {X : Type} [TopologicalSpace X]
    (θ : C(X, TopCat.infiniteGrassmannian d)) (N : ℕ) : IsScanWeakEquivalence θ N ↔
      ∀ i : Fin N, 1 ≤ (i : ℕ) → SSet.IsWeakEquivalence (scanningMap (kind θ N) d i) :=
  forall₂_congr fun i _ => isWeakEquivalence_scanAxis_iff _ _ i

end Published2.Links.ManifoldSpace
