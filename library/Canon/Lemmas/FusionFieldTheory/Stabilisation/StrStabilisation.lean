import Canon.Bordism.Higher.FrameRestriction
import Canon.Lemmas.Bordism.Higher.StabilisationMap
import Canon.Lemmas.FusionFieldTheory.Stabilisation.TruncationPrecomp

/-!
# Stabilising structured bordisms

A map of bundles from `E ⊕ ℝ` over `X` to `E'` over `X'` that is a linear isomorphism on fibres
makes the product of a bordism with an `(X, E)`-structure and the open unit interval, in a new
last box direction, a bordism with an `(X', E')`-structure: a tangent vector goes to the image of
the structure of its old part and of its last coordinate.  This commutes with all the structure
maps, so it is a map of `Γ`-objects, to the extension of the source or, transposed, to the
truncation of the target.

## Main definitions

* `FusionFieldTheory.Stabilise.IsStabilisingIso Φ`: `Φ` is such a map of bundles.
* `FusionFieldTheory.Stabilise.stabiliseTuple Φ hΦ`: the stabilised tuple.
* `FusionFieldTheory.Stabilise.stabilise Φ hΦ`,
  `FusionFieldTheory.Stabilise.stabiliseTruncated Φ hΦ`: the two forms of the map of `Γ`-objects.
* `FusionFieldTheory.Stabilise.appendSpeed n`: the map for framings, giving the stabilisation of
  framed bordisms.

## Main results

* `FusionFieldTheory.Stabilise.frame_stabiliseTruncated`: stabilising the structure of a family of
  frames gives the structure of the frames with the last direction appended.
-/

open CategoryTheory MonoidalCategory Opposite Bundle HigherCat

open HigherBord

namespace FusionFieldTheory.Stabilise

/-- `Φ` carries `E x × ℝ` by a linear isomorphism to the fibre of `E'` over the image of `x`
under a continuous map of bases, and is continuous. -/
def IsStabilisingIso {X X' : Type} {F F' : Type} {E : X → Type} {E' : X' → Type}
    [TopologicalSpace X] [TopologicalSpace X']
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
    [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)] [TopologicalSpace (TotalSpace F' E')]
    (Φ : TotalSpace F E × ℝ → TotalSpace F' E') : Prop :=
  Continuous Φ ∧ ∃ (ψ : X → X') (Ψ : ∀ x, (E x × ℝ) ≃ₗ[ℝ] E' (ψ x)), Continuous ψ ∧
    ∀ p : TotalSpace F E × ℝ, Φ p = TotalSpace.mk' F' (ψ p.1.proj) (Ψ p.1.proj (p.1.snd, p.2))

variable {r n d l m m' : ℕ} {X X' : Type} {F F' : Type} {E : X → Type} {E' : X' → Type}

/-! ### Graphs -/

/-- The product of a point of a graph with a time `t` and a speed `τ`, its value moved by `Φ`. -/
def stabilisePoint (Φ : TotalSpace F E × ℝ → TotalSpace F' E') (z : GraphInf F E d l)
    (t τ : ℝ) : GraphInf F' E' (d + 1) l :=
  (((z.1.1.1, Fin.snoc (α := fun _ => ℝ) z.1.1.2.1 t, z.1.1.2.2),
      (z.1.2.1, Fin.snoc (α := fun _ => ℝ) z.1.2.2 τ)), Φ (z.2, τ))

/-- The products with the open unit interval of the points of a subset of the graph space. -/
def stabiliseGraph (Φ : TotalSpace F E × ℝ → TotalSpace F' E') (G : Set (GraphInf F E d l)) :
    Set (GraphInf F' E' (d + 1) l) :=
  {z | ∃ z₀ ∈ G, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ τ : ℝ, z = stabilisePoint Φ z₀ t τ}

/-- A point lies in a stabilised subset exactly when the point under it lies in the subset with
some value that `Φ` carries, with the last speed, to its value, and its last time lies strictly
between `0` and `1`. -/
theorem mem_stabiliseGraph_iff (Φ : TotalSpace F E × ℝ → TotalSpace F' E')
    (G : Set (GraphInf F E d l)) (z : GraphInf F' E' (d + 1) l) :
    z ∈ stabiliseGraph Φ G ↔ z.1.1.2.1 (Fin.last d) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ e, (((z.1.1.1, fun i => z.1.1.2.1 i.castSucc, z.1.1.2.2),
          (z.1.2.1, fun i => z.1.2.2 i.castSucc)), e) ∈ G ∧
        z.2 = Φ (e, z.1.2.2 (Fin.last d)) := by
  constructor
  · rintro ⟨⟨⟨⟨v, x, s⟩, u, w⟩, e⟩, hz₀, t, ht, τ, rfl⟩
    simp only [stabilisePoint, Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨ht, e, hz₀, rfl⟩
  · obtain ⟨⟨⟨v, x, s⟩, u, w⟩, e'⟩ := z
    rintro ⟨ht, e, he, he'⟩
    refine ⟨_, he, x (Fin.last d), ht, w (Fin.last d), ?_⟩
    exact Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (Fin.snoc_init_self x).symm rfl))
      (Prod.ext rfl (Fin.snoc_init_self w).symm)) he'

/-- Stabilising commutes with preimages under the maps of vertex sets. -/
theorem stabiliseGraph_preimage_map (Φ : TotalSpace F E × ℝ → TotalSpace F' E')
    (f : Fin (m' + 1) → Fin (l + 1)) (G : Set (GraphInf F E d l)) :
    stabiliseGraph Φ (GraphInf.map f ⁻¹' G) = GraphInf.map f ⁻¹' stabiliseGraph Φ G := by
  ext z
  rw [Set.mem_preimage, mem_stabiliseGraph_iff, mem_stabiliseGraph_iff]
  rfl

/-- Stabilising commutes with unions. -/
theorem stabiliseGraph_iUnion₂ (Φ : TotalSpace F E × ℝ → TotalSpace F' E') {ι : Sort*}
    {κ : ι → Sort*} (G : ∀ i, κ i → Set (GraphInf F E d l)) :
    stabiliseGraph Φ (⋃ i, ⋃ j, G i j) = ⋃ i, ⋃ j, stabiliseGraph Φ (G i j) := by
  ext z
  simp only [mem_stabiliseGraph_iff, Set.mem_iUnion]
  tauto

/-- Stabilising the part over a box gives the part over the box with the unit interval added. -/
theorem stabiliseGraph_inter_box (Φ : TotalSpace F E × ℝ → TotalSpace F' E')
    {k : Fin (d + 1) → ℕ} (I : ∀ i : Fin d, IntSimplex (k i.castSucc) l)
    (G : Set (GraphInf F E d l)) :
    stabiliseGraph Φ (G ∩ {z | z.1.1.2 ∈ boxFamily I}) =
      stabiliseGraph Φ G ∩ {z | z.1.1.2 ∈ boxFamily (prodIntervals I)} := by
  ext z
  simp only [mem_stabiliseGraph_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    mem_boxFamily_prodIntervals, Set.mem_Ioo]
  tauto

section Structured

variable [TopologicalSpace X] [TopologicalSpace X'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)] [TopologicalSpace (TotalSpace F' E')]
  [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']

/-! ### Simplices -/

/-- A structured simplex has a product with the open unit interval whose graph is the stabilised
graph. -/
theorem exists_stabiliseSimplex {k : Fin (d + 1) → ℕ}
    {Φ : TotalSpace F E × ℝ → TotalSpace F' E'} (hΦ : IsStabilisingIso Φ)
    (σ : StrSimplex F E r n d (fun i => k i.castSucc) l) :
    ∃ τ : StrSimplex F' E' r (n + 1) (d + 1) k l,
      τ.I = prodIntervals σ.I ∧ τ.graphInf = stabiliseGraph Φ σ.graphInf := by
  obtain ⟨hc, ψ, Ψ, hψ, h⟩ := hΦ
  let P := σ.toPBordSimplex.prodInterval (k := k)
  let drop : verticalBundle P.M → verticalBundle σ.M := fun q =>
    ⟨(Total.dropBox q.1.1, (q.1.2.1, fun i => q.1.2.2 i.castSucc)), q.2.1.1,
      (σ.toPBordSimplex.mem_verticalSpace_prodInterval q.2.1 q.1.2).1 q.2.2⟩
  have hdrop : Continuous drop :=
    Continuous.subtype_mk
      ((Total.continuous_dropBox.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
          (continuous_pi fun i => (continuous_apply i.castSucc).comp
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))) _
  have htot : Continuous fun q : verticalBundle P.M =>
      Φ (σ.total (drop q), q.1.2.2 (Fin.last d)) :=
    hc.comp ((σ.continuous_total.comp hdrop).prodMk ((continuous_apply (Fin.last d)).comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
  let τ : StrSimplex F' E' r (n + 1) (d + 1) k l :=
    StrSimplex.ofContinuous P (fun x => ψ (σ.base ⟨Total.dropBox x.1, x.2.1⟩))
      (hψ.comp (σ.continuous_base.comp
        ((Total.continuous_dropBox.comp continuous_subtype_val).subtype_mk _)))
      (fun x => (σ.toPBordSimplex.verticalSpaceProdInterval x).trans
        (((σ.triv ⟨Total.dropBox x.1, x.2.1⟩).prodCongr (LinearEquiv.refl ℝ ℝ)).trans (Ψ _)))
      (htot.congr fun q => h _)
  have hτ : ∀ q : verticalBundle τ.M, τ.total q = Φ (σ.total (drop q), q.1.2.2 (Fin.last d)) :=
    fun q => (h (σ.total (drop q), q.1.2.2 (Fin.last d))).symm
  refine ⟨τ, rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨_, ⟨drop q, rfl⟩, q.1.1.2.1 (Fin.last d), q.2.1.2, q.1.2.2 (Fin.last d), ?_⟩
    exact Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (Fin.snoc_init_self q.1.1.2.1).symm rfl))
      (Prod.ext rfl (Fin.snoc_init_self q.1.2.2).symm)) (hτ q)
  · rintro ⟨_, ⟨q, rfl⟩, t, ht, u, rfl⟩
    let x : Total r (d + 1) l :=
      (q.1.1.1, Fin.snoc (α := fun _ => ℝ) q.1.1.2.1 t, q.1.1.2.2)
    let v : (Fin r → ℝ) × (Fin (d + 1) → ℝ) := (q.1.2.1, Fin.snoc (α := fun _ => ℝ) q.1.2.2 u)
    have hd : Total.dropBox x = q.1.1 :=
      Prod.ext rfl (Prod.ext (funext fun i => by simp [x, Total.dropBox]) rfl)
    have hvd : ((v.1, fun i : Fin d => v.2 i.castSucc) : (Fin r → ℝ) × (Fin d → ℝ)) = q.1.2 :=
      Prod.ext rfl (funext fun i => by simp [v])
    have hx : x ∈ Total.prodInterval σ.M := ⟨hd.symm ▸ q.2.1, by simpa [x] using ht⟩
    have hv : v ∈ verticalSpace (Total.prodInterval σ.M) x := by
      refine (σ.toPBordSimplex.mem_verticalSpace_prodInterval hx v).2 ?_
      rw [hvd, hd]
      exact q.2.2
    refine ⟨⟨(x, v), hx, hv⟩, Prod.ext rfl ?_⟩
    change τ.total ⟨(x, v), hx, hv⟩ = Φ (σ.total q, u)
    have hq : σ.total (drop ⟨(x, v), hx, hv⟩) = σ.total q := σ.total_congr (Prod.ext hd hvd)
    rw [hτ, hq]
    exact congrArg (fun w => Φ (σ.total q, w)) (Fin.snoc_last (α := fun _ => ℝ) u q.1.2.2)

/-! ### Tuples -/

variable {k k' : Fin (d + 1) → ℕ}

/-- The tuple of the products with the open unit interval, structured through `Φ`. -/
def stabiliseTuple (Φ : TotalSpace F E × ℝ → TotalSpace F' E') (hΦ : IsStabilisingIso Φ)
    (p : StableStrTuple F E n d m (fun i => k i.castSucc) l) :
    StableStrTuple F' E' (n + 1) (d + 1) m k l :=
  ⟨(prodIntervals p.1.1, fun β => stabiliseGraph Φ (p.1.2 β)), by
    obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
    refine ⟨⟨r, fun β => ?_⟩, fun β β' hββ' => ?_⟩
    · obtain ⟨σ, hI, hG⟩ := h β
      obtain ⟨τ, hτI, hτG⟩ := exists_stabiliseSimplex (k := k) hΦ σ
      exact ⟨τ, by rw [hτI, hI], by rw [hτG, hG]⟩
    · refine Set.disjoint_left.2 ?_
      rintro y ⟨z, hz, rfl⟩ ⟨z', hz', hzz'⟩
      obtain ⟨-, e, he, -⟩ := (mem_stabiliseGraph_iff Φ _ z).1 hz
      obtain ⟨-, e', he', -⟩ := (mem_stabiliseGraph_iff Φ _ z').1 hz'
      refine Set.disjoint_left.1 (hdisj hββ') ⟨_, he, rfl⟩ ⟨_, he', ?_⟩
      have hzz'' : z'.1.1 = z.1.1 := hzz'
      simp only [hzz'']⟩

variable {Φ : TotalSpace F E × ℝ → TotalSpace F' E'} (hΦ : IsStabilisingIso Φ)

/-- Stabilising commutes with the spatial structure maps. -/
theorem stabiliseTuple_spatial (f : Fin (m' + 1) → Fin (l + 1))
    (p : StableStrTuple F E n d m (fun i => k i.castSucc) l) :
    stabiliseTuple Φ hΦ (p.spatial f) = (stabiliseTuple (k := k) Φ hΦ p).spatial f :=
  Subtype.ext (Prod.ext (prodIntervals_spatial f p.1.1)
    (funext fun β => stabiliseGraph_preimage_map Φ f (p.1.2 β)))

/-- Stabilising commutes with the simplicial structure maps. -/
theorem stabiliseTuple_reindex (g : ∀ i : Fin (d + 1), Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple F E n d m (fun i => k i.castSucc) l) :
    stabiliseTuple Φ hΦ (p.reindex fun i => g i.castSucc) =
      (stabiliseTuple (k := k) Φ hΦ p).reindex g := by
  refine Subtype.ext (Prod.ext (prodIntervals_reindex g p.1.1) (funext fun β => ?_))
  change stabiliseGraph Φ (p.1.2 β ∩
      {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i.castSucc)}) =
    stabiliseGraph Φ (p.1.2 β) ∩
      {z | z.1.1.2 ∈ boxFamily fun i => (prodIntervals p.1.1 i).reindex (g i)}
  rw [← prodIntervals_reindex g p.1.1]
  exact stabiliseGraph_inter_box Φ _ _

/-- Stabilising commutes with the action of maps of pointed sets. -/
theorem stabiliseTuple_gamma {m'' : ℕ} (f : Fin (m + 1) → Fin (m'' + 1))
    (p : StableStrTuple F E n d m (fun i => k i.castSucc) l) :
    stabiliseTuple Φ hΦ (p.gamma f) = (stabiliseTuple (k := k) Φ hΦ p).gamma f :=
  Subtype.ext (Prod.ext rfl (funext fun _ => stabiliseGraph_iUnion₂ Φ _))

/-! ### The map of `Γ`-objects -/

/-- The products with the open unit interval, structured through `Φ`, as a map from the extension
of the structured bordisms to those one dimension higher. -/
noncomputable def stabilise (n d : ℕ) (Φ : TotalSpace F E × ℝ → TotalSpace F' E')
    (hΦ : IsStabilisingIso Φ) :
    PBordStrGamma F E n d ⋙ NUpleSimplicialSpace.extensionFunctor d ⟶
      PBordStrGamma F' E' (n + 1) (d + 1) where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun p =>
            stabiliseTuple (k := fun i => (K.unop i).len) Φ hΦ p
          naturality := fun L L' f => by
            ext p : 3
            exact stabiliseTuple_spatial (k := fun i => (K.unop i).len) hΦ
              f.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact stabiliseTuple_reindex hΦ (fun i => (g.unop i).toOrderHom) p }
  naturality m m' f := by
    ext K L p : 6
    exact stabiliseTuple_gamma (k := fun i => (K.unop i).len) hΦ f.hom.toFun p

/-- The stabilisation, transposed: into the truncation of the bordisms one dimension higher. -/
noncomputable def stabiliseTruncated (n d : ℕ)
    (Φ : TotalSpace F E × ℝ → TotalSpace F' E') (hΦ : IsStabilisingIso Φ) :
    PBordStrGamma F E n d ⟶
      PBordStrGamma F' E' (n + 1) (d + 1) ⋙ NUpleSimplicialSpace.truncation d 1 :=
  Functor.whiskerLeft (PBordStrGamma F E n d) (truncationUnit d) ≫
    Functor.whiskerRight (stabilise n d Φ hΦ) (NUpleSimplicialSpace.truncation d 1)

end Structured

/-! ### Framings and frames -/

/-- The map of trivial bundles that appends the speed as the last coordinate. -/
noncomputable def appendSpeed (n : ℕ)
    (p : TotalSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))) ×
      ℝ) :
    TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin (n + 1)))) :=
  ⟨PUnit.unit, euclideanSnoc n (p.1.snd, p.2)⟩

/-- Appending the speed is a stabilising map of bundles. -/
theorem isStabilisingIso_appendSpeed (n : ℕ) : IsStabilisingIso (appendSpeed n) := by
  refine ⟨?_, id, fun _ => euclideanSnoc n, continuous_id, fun _ => rfl⟩
  refine (Bundle.Trivial.isInducing_toProd PUnit.{1}
    (EuclideanSpace ℝ (Fin (n + 1)))).continuous_iff.2 ?_
  exact continuous_const.prodMk ((continuous_euclideanSnoc n).comp
    (((continuous_snd.comp (Bundle.Trivial.isInducing_toProd PUnit.{1}
      (EuclideanSpace ℝ (Fin n))).continuous).comp continuous_fst).prodMk continuous_snd))

/-- For framings the stabilisation is the product of framed bordisms with the interval. -/
theorem stabilise_appendSpeed (n : ℕ) :
    stabilise n n (appendSpeed n) (isStabilisingIso_appendSpeed n) =
      PBordFrGamma.stabilisationMap n :=
  rfl

section Frames

variable [TopologicalSpace X] [TopologicalSpace X'] {E : X → Type} {E' : X' → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E']
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E']

/-- The frame `b'` of `E'` is the image under `Φ` of the frame `b` of `E` followed by the unit of
the line. -/
def IsStabilisedFrame
    (Φ : TotalSpace (EuclideanSpace ℝ (Fin n)) E × ℝ →
      TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E')
    (b : OrthonormalFrameB n E) (b' : OrthonormalFrameB (n + 1) E') : Prop :=
  ∀ i : Fin (n + 1), TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) b'.proj (b'.basis i) =
    Fin.lastCases (Φ (TotalSpace.mk' _ b.proj 0, 1))
      (fun j => Φ (TotalSpace.mk' _ b.proj (b.basis j), 0)) i

variable {Φ : TotalSpace (EuclideanSpace ℝ (Fin n)) E × ℝ →
  TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E'}

omit [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E']
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E'] in
/-- The map of a stabilised family of frames is the map of the family followed by `Φ`. -/
theorem frameTotal_appendSpeed (hΦ : IsStabilisingIso Φ) (β : ExtSimplex l → OrthonormalFrameB n E)
    (β' : ExtSimplex l → OrthonormalFrameB (n + 1) E')
    (h : ∀ s, IsStabilisedFrame Φ (β s) (β' s)) (s : ExtSimplex l)
    (e : TotalSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))))
    (τ : ℝ) : frameTotal β' (s, appendSpeed n (e, τ)) = Φ (frameTotal β (s, e), τ) := by
  obtain ⟨-, ψ, Ψ, -, hΨ⟩ := hΦ
  have hs := h s
  rw [frameTotal_eq_sum, frameTotal_eq_sum, hΨ]
  simp only [IsStabilisedFrame] at hs
  revert hs
  generalize β' s = b'
  obtain ⟨y, c⟩ := b'
  generalize β s = b
  obtain ⟨x, d⟩ := b
  intro hs
  obtain rfl : y = ψ x := by
    have h₁ := hs (Fin.last n)
    rw [Fin.lastCases_last, hΨ] at h₁
    exact congrArg TotalSpace.proj h₁
  have hlast : c (Fin.last n) = Ψ x (0, 1) := by
    have h₁ := hs (Fin.last n)
    rw [Fin.lastCases_last, hΨ] at h₁
    exact TotalSpace.mk_injective _ h₁
  have hcast : ∀ j : Fin n, c j.castSucc = Ψ x (d j, 0) := fun j => by
    have h₁ := hs j.castSucc
    rw [Fin.lastCases_castSucc, hΨ] at h₁
    exact TotalSpace.mk_injective _ h₁
  refine congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) (ψ x)) ?_
  change ∑ i : Fin (n + 1), (euclideanSnoc n (e.snd, τ)) i • c i =
    Ψ x (∑ i, (e.snd : EuclideanSpace ℝ (Fin n)) i • d i, τ)
  have hsplit : ((∑ i, (e.snd : EuclideanSpace ℝ (Fin n)) i • d i, τ) : E x × ℝ) =
      ∑ i, (e.snd : EuclideanSpace ℝ (Fin n)) i • ((d i, 0) : E x × ℝ) + τ • ((0, 1) : E x × ℝ) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hsplit, map_add, map_sum, map_smul, Fin.sum_univ_castSucc, hlast]
  simp [hcast, ← map_smul]

/-- Stabilising the structure of a family of frames gives the structure of the stabilised
frames on the product with the interval. -/
theorem frame_stabiliseTuple (hΦ : IsStabilisingIso Φ) {k : Fin (d + 1) → ℕ}
    (β : C(ExtSimplex l, OrthonormalFrameB n E))
    (β' : C(ExtSimplex l, OrthonormalFrameB (n + 1) E'))
    (h : ∀ s, IsStabilisedFrame Φ (β s) (β' s))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))) n d m (fun i => k i.castSucc) l) :
    stabiliseTuple Φ hΦ (p.frame β) =
      (stabiliseTuple (k := k) (appendSpeed n) (isStabilisingIso_appendSpeed n) p).frame β' := by
  refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
  ext z
  constructor
  · rintro ⟨_, ⟨z₀, hz₀, rfl⟩, t, ht, τ, rfl⟩
    exact ⟨_, ⟨z₀, hz₀, t, ht, τ, rfl⟩,
      Prod.ext rfl (frameTotal_appendSpeed hΦ β β' h _ z₀.2 τ)⟩
  · rintro ⟨_, ⟨z₀, hz₀, t, ht, τ, rfl⟩, rfl⟩
    exact ⟨_, ⟨z₀, hz₀, rfl⟩, t, ht, τ,
      Prod.ext rfl (frameTotal_appendSpeed hΦ β β' h _ z₀.2 τ)⟩

/-- Stabilisation into the truncation carries the pairing with frames to the pairing with the
stabilised frames. -/
theorem frame_stabiliseTruncated (hΦ : IsStabilisingIso Φ) {Y : Type}
    [TopologicalSpace Y] (a : C(Y, OrthonormalFrameB n E))
    (a' : C(Y, OrthonormalFrameB (n + 1) E')) (h : ∀ y, IsStabilisedFrame Φ (a y) (a' y))
    (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((_ : SSet) ◁ extSing.map a ≫ PBordFrGamma.frame E m K) ≫
        ((stabiliseTruncated n d Φ hΦ).app m).app K =
      (((stabiliseTruncated n d (appendSpeed n)
          (isStabilisingIso_appendSpeed n)).app m).app K ⊗ₘ extSing.map a') ≫
        PBordFrGamma.frame E' m ((appendZeroFunctor d 1).op.obj K) := by
  ext L x
  have key := fun g => congrArg (fun f => f.app L (x.1, (extSing.map a).app L x.2))
    (PBordFrGamma.frame_map (E := E) (n := n) m (K := K)
      (K' := op ((initFunctor d).obj ((appendZeroFunctor d 1).obj K.unop))) g)
  refine (congrArg (fun p => ((stabilise n d Φ hΦ).app m).app
    (op ((appendZeroFunctor d 1).obj K.unop)) |>.app L p) (key _).symm).trans ?_
  exact frame_stabiliseTuple hΦ _ _ (fun s => h _) _

end Frames

end FusionFieldTheory.Stabilise
