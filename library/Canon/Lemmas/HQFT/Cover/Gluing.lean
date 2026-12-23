import Canon.Lemmas.HQFT.Cover.Lifts

/-!
# The homomorphism of a glued X-cobordism on lifts

An X-cobordism `W` glued from two pieces `W₀` and `W₁` along an X-homeomorphism `f` of the
outgoing base of `W₀` onto the incoming base of `W₁` is covered by two closed copies of the
pieces, which meet in the common base. A lift of the characteristic map of `W` through a map `p`
is therefore the same as a pair of lifts on the pieces whose restrictions to the common base
correspond under `f`: two continuous maps on the closed pieces that agree where the pieces meet
paste to one continuous map. Counting lifts with a given incoming restriction piece by piece,
the homomorphism `coverTau` of `W` is the composite of the homomorphisms of `W₀` and `W₁`.

## Main statements

* `HQFT.Model.exists_continuousMap_sumElim`: two continuous maps on two closed pieces that cover
  a space, agreeing where the pieces meet, paste to a continuous map on the space.
* `HQFT.Model.exists_lift_of_pieces`: two lifts on the pieces of a glued X-cobordism that agree
  on the common base are the restrictions of a lift on the glued X-cobordism.
* `HQFT.Model.coverTau_gluing`: the homomorphism of a glued X-cobordism is the composite of the
  homomorphisms of its pieces.
-/

open Set

noncomputable section

namespace HQFT.Model

universe v w

variable {E : Type} [TopologicalSpace E] {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}
  {p : C(E, X)}

/-- Two continuous maps on two closed pieces that cover a space, agreeing wherever the pieces
meet, paste to a continuous map on the space. -/
theorem exists_continuousMap_sumElim {A B Z Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] [TopologicalSpace Y] {j₀ : A → Z} {j₁ : B → Z}
    (h₀ : Topology.IsClosedEmbedding j₀) (h₁ : Topology.IsClosedEmbedding j₁)
    (hu : range j₀ ∪ range j₁ = univ) (F₀ : C(A, Y)) (F₁ : C(B, Y))
    (hc : ∀ a b, j₀ a = j₁ b → F₀ a = F₁ b) :
    ∃ F : C(Z, Y), (∀ a, F (j₀ a) = F₀ a) ∧ ∀ b, F (j₁ b) = F₁ b := by
  let q : C(A ⊕ B, Z) := ⟨Sum.elim j₀ j₁, h₀.continuous.sumElim h₁.continuous⟩
  have hq : Topology.IsQuotientMap q :=
    (h₀.isClosedMap.sumElim h₁.isClosedMap).isQuotientMap q.continuous fun z => by
      rcases (hu ▸ mem_univ z : z ∈ range j₀ ∪ range j₁) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      exacts [⟨Sum.inl a, rfl⟩, ⟨Sum.inr b, rfl⟩]
  let g : C(A ⊕ B, Y) := ⟨Sum.elim F₀ F₁, F₀.continuous.sumElim F₁.continuous⟩
  have hg : Function.FactorsThrough g q := by
    rintro (a | b) (a' | b') h
    · exact congrArg F₀ (h₀.injective h)
    · exact hc a b' h
    · exact (hc a' b h.symm).symm
    · exact congrArg F₁ (h₁.injective h)
  exact ⟨hq.lift g hg, fun a => DFunLike.congr_fun (hq.lift_comp g hg) (Sum.inl a),
    fun b => DFunLike.congr_fun (hq.lift_comp g hg) (Sum.inr b)⟩

variable {W₀ W₁ W : XCobordism.{0} X x n} {f : W₀.xBase₁.XHomeomorph W₁.xBase₀}

/-- The restriction of a lift on a glued X-cobordism to its first piece. -/
def Lifts.piece₀ (G : XCobordism.Gluing W₀ W₁ W f) (H : Lifts p W.charMap) :
    Lifts p W₀.charMap :=
  H.pull ⟨G.j₀, G.isClosedEmbedding₀.continuous⟩ G.charMap₀

/-- The restriction of a lift on a glued X-cobordism to its second piece. -/
def Lifts.piece₁ (G : XCobordism.Gluing W₀ W₁ W f) (H : Lifts p W.charMap) :
    Lifts p W₁.charMap :=
  H.pull ⟨G.j₁, G.isClosedEmbedding₁.continuous⟩ G.charMap₁

/-- The incoming restriction of a lift on a glued X-cobordism is that of its restriction to the
first piece, transported to the incoming base of the glued X-cobordism. -/
theorem Lifts.res₀_piece₀ (G : XCobordism.Gluing W₀ W₁ W f) (H : Lifts p W.charMap) :
    liftsCongr p G.base₀ (H.piece₀ G).res₀ = H.res₀ := by
  refine Lifts.ext fun z => ?_
  obtain ⟨m, rfl⟩ : ∃ m, G.base₀.toDiffeomorph m = z :=
    ⟨G.base₀.toDiffeomorph.symm z, G.base₀.toDiffeomorph.apply_symm_apply z⟩
  rw [liftsCongr_apply]
  exact congrArg H.1 (G.incl₀_comp m)

/-- The outgoing restriction of a lift on a glued X-cobordism is that of its restriction to the
second piece, transported to the outgoing base of the glued X-cobordism. -/
theorem Lifts.res₁_piece₁ (G : XCobordism.Gluing W₀ W₁ W f) (H : Lifts p W.charMap) :
    liftsCongr p G.base₁ (H.piece₁ G).res₁ = H.res₁ := by
  refine Lifts.ext fun z => ?_
  obtain ⟨m, rfl⟩ : ∃ m, G.base₁.toDiffeomorph m = z :=
    ⟨G.base₁.toDiffeomorph.symm z, G.base₁.toDiffeomorph.apply_symm_apply z⟩
  rw [liftsCongr_apply]
  exact congrArg H.1 (G.incl₁_comp m)

/-- The restrictions of a lift on a glued X-cobordism to the two pieces agree on the common
base: the outgoing restriction of the first, transported along the gluing X-homeomorphism, is the
incoming restriction of the second. -/
theorem Lifts.res₁_piece₀ (G : XCobordism.Gluing W₀ W₁ W f) (H : Lifts p W.charMap) :
    liftsCongr p f (H.piece₀ G).res₁ = (H.piece₁ G).res₀ := by
  refine Lifts.ext fun z => ?_
  obtain ⟨m, rfl⟩ : ∃ m, f.toDiffeomorph m = z :=
    ⟨f.toDiffeomorph.symm z, f.toDiffeomorph.apply_symm_apply z⟩
  rw [liftsCongr_apply]
  exact congrArg H.1 (G.glue m)

/-- A lift on a glued X-cobordism is determined by its restrictions to the two pieces. -/
theorem Lifts.eq_of_pieces (G : XCobordism.Gluing W₀ W₁ W f) {H H' : Lifts p W.charMap}
    (h₀ : H.piece₀ G = H'.piece₀ G) (h₁ : H.piece₁ G = H'.piece₁ G) : H = H' := by
  refine Lifts.ext fun z => ?_
  rcases (G.range_union ▸ mem_univ z : z ∈ range G.j₀ ∪ range G.j₁) with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact congrArg (fun L : Lifts p W₀.charMap => L.1 a) h₀
  · exact congrArg (fun L : Lifts p W₁.charMap => L.1 b) h₁

/-- Two lifts on the pieces of a glued X-cobordism that agree on the common base are the
restrictions of a lift on the glued X-cobordism. -/
theorem exists_lift_of_pieces (G : XCobordism.Gluing W₀ W₁ W f) (H₀ : Lifts p W₀.charMap)
    (H₁ : Lifts p W₁.charMap) (h : liftsCongr p f H₀.res₁ = H₁.res₀) :
    ∃ H : Lifts p W.charMap, H.piece₀ G = H₀ ∧ H.piece₁ G = H₁ := by
  obtain ⟨F, hF₀, hF₁⟩ := exists_continuousMap_sumElim G.isClosedEmbedding₀
    G.isClosedEmbedding₁ G.range_union H₀.1 H₁.1 fun a b hab => by
      obtain ⟨m, hm⟩ : G.j₀ a ∈ range (G.j₀ ∘ W₀.incl₁) :=
        G.range_inter ▸ ⟨⟨a, rfl⟩, ⟨b, hab.symm⟩⟩
      have ha : W₀.incl₁ m = a := G.isClosedEmbedding₀.injective hm
      have hb : W₁.incl₀ (f.toDiffeomorph m) = b :=
        G.isClosedEmbedding₁.injective (by rw [← hab, ← ha, G.glue])
      rw [← ha, ← hb]
      exact (liftsCongr_apply f H₀.res₁ m).symm.trans
        (congrArg (fun L : Lifts p W₁.xBase₀.charMap => L.1 (f.toDiffeomorph m)) h)
  refine ⟨⟨F, fun z => ?_⟩, Lifts.ext hF₀, Lifts.ext hF₁⟩
  rcases (G.range_union ▸ mem_univ z : z ∈ range G.j₀ ∪ range G.j₁) with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [hF₀, G.charMap₀]
    exact H₀.2 a
  · rw [hF₁, G.charMap₁]
    exact H₁.2 b

variable (K : Type w) [CommRing K]

/-- The sum over the lifts on a glued X-cobordism with a given incoming restriction is the sum
over the lifts on the first piece with that incoming restriction of the sums over the lifts on
the second piece that continue them. -/
theorem coverTauVec_gluing (G : XCobordism.Gluing W₀ W₁ W f) [Finite (Lifts p W₀.charMap)]
    [Finite (Lifts p W₁.charMap)] (a : Lifts p W₀.xBase₀.charMap) :
    coverTauVec p K W (liftsCongr p G.base₀ a) =
      ∑ᶠ H₀ : {H₀ : Lifts p W₀.charMap // H₀.res₀ = a},
        ∑ᶠ H₁ : {H₁ : Lifts p W₁.charMap // H₁.res₀ = liftsCongr p f H₀.1.res₁},
          Finsupp.single (liftsCongr p G.base₁ H₁.1.res₁) (1 : K) := by
  classical
  have := Fintype.ofFinite {H₀ : Lifts p W₀.charMap // H₀.res₀ = a}
  have : ∀ H₀ : {H₀ : Lifts p W₀.charMap // H₀.res₀ = a},
      Fintype {H₁ : Lifts p W₁.charMap // H₁.res₀ = liftsCongr p f H₀.1.res₁} :=
    fun _ => Fintype.ofFinite _
  let Φ : {H : Lifts p W.charMap // H.res₀ = liftsCongr p G.base₀ a} →
      Σ H₀ : {H₀ : Lifts p W₀.charMap // H₀.res₀ = a},
        {H₁ : Lifts p W₁.charMap // H₁.res₀ = liftsCongr p f H₀.1.res₁} := fun H =>
    ⟨⟨H.1.piece₀ G, (liftsCongr p G.base₀).injective ((H.1.res₀_piece₀ G).trans H.2)⟩,
      ⟨H.1.piece₁ G, (H.1.res₁_piece₀ G).symm⟩⟩
  have hΦ : Function.Bijective Φ := by
    refine ⟨fun H H' h => Subtype.ext (Lifts.eq_of_pieces G ?_ ?_), ?_⟩
    · exact congrArg (fun s => s.1.1) h
    · exact congrArg (fun s => s.2.1) h
    · rintro ⟨⟨H₀, h₀⟩, ⟨H₁, h₁⟩⟩
      obtain ⟨H, rfl, rfl⟩ := exists_lift_of_pieces G H₀ H₁ h₁.symm
      exact ⟨⟨H, by rw [← H.res₀_piece₀ G, h₀]⟩, rfl⟩
  rw [coverTauVec, finsum_eq_of_bijective Φ hΦ (g := fun s => Finsupp.single
    (liftsCongr p G.base₁ s.2.1.res₁) (1 : K)) fun H => by rw [← H.1.res₁_piece₁ G],
    finsum_eq_sum_of_fintype, Fintype.sum_sigma, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun H₀ _ => (finsum_eq_sum_of_fintype _).symm

/-- The homomorphism `coverTau` of an X-cobordism glued from two pieces is the composite of the
homomorphisms of the pieces. -/
theorem coverTau_gluing (K : Type w) [CommRing K] {W₀ W₁ W : XCobordism.{0} X x n}
    (f : W₀.xBase₁.XHomeomorph W₁.xBase₀) (G : XCobordism.Gluing W₀ W₁ W f)
    [Finite (Lifts p W₀.charMap)] [Finite (Lifts p W₁.charMap)] :
    coverTau p K W ∘ₗ (coverAct p K G.base₀).toLinearMap =
      (coverAct p K G.base₁).toLinearMap ∘ₗ coverTau p K W₁ ∘ₗ (coverAct p K f).toLinearMap ∘ₗ
        coverTau p K W₀ := by
  classical
  refine Finsupp.lhom_ext fun a r => ?_
  have := Fintype.ofFinite {H₀ : Lifts p W₀.charMap // H₀.res₀ = a}
  have : ∀ b : Lifts p W₁.xBase₀.charMap,
      Fintype {H₁ : Lifts p W₁.charMap // H₁.res₀ = b} := fun _ => Fintype.ofFinite _
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coverAct_single, coverTau_single,
    coverTauVec_gluing K G a, map_smul]
  congr 1
  simp only [coverTauVec, finsum_eq_sum_of_fintype, map_sum, coverAct_single, coverTau_single,
    one_smul]

end HQFT.Model
