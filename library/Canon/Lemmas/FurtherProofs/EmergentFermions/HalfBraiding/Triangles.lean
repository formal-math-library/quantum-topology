import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy

/-!
# Natural triangles

A triangle over an object `t` is an invertible 2-morphism `f ≫ q ≅ p` with `p` and `q` into `t`. For
two triangles over an equivalence `q` there is a 2-morphism `f ⟶ g` that respects them, and it is
natural if the triangles are.

## Main results

* `FurtherProofs.EmergentFermions.exists_respects`: 2-morphisms from triangles.
* `FurtherProofs.EmergentFermions.squareComm_of_respects`: their naturality.
* `FurtherProofs.EmergentFermions.unitPrism₁_respects`: the first unit equation of a monoidal
  bicategory in terms of triangles.
-/

universe w v u

open CategoryTheory Bicategory

namespace FurtherProofs.EmergentFermions

open Checks.MonoidalBicategory

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {a b t a' b' t' : B}

/-- Two triangles over an equivalence are respected by an invertible 2-morphism. -/
theorem exists_respects {f g : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} (hq : Bicategory.IsEquivalence q)
    (φ : f ≫ q ≅ p) (ψ : g ≫ q ≅ p) : ∃ σ : f ≅ g, Respects φ ψ σ.hom := by
  obtain ⟨q', ⟨u'⟩, ⟨c₂⟩⟩ := hq
  let E := (Bicategory.Equivalence.mkOfAdjointifyCounit u' c₂).postcompEquivalence a
  have h : (E.fullyFaithfulFunctor.preimageIso (φ ≪≫ ψ.symm)).hom ▷ q = φ.hom ≫ ψ.inv :=
    E.fullyFaithfulFunctor.map_preimage (φ.hom ≫ ψ.inv)
  refine ⟨E.fullyFaithfulFunctor.preimageIso (φ ≪≫ ψ.symm), ?_⟩
  unfold Respects
  rw [h]
  simp

/-- A triangle of a composite comes from one of its second factor. -/
theorem exists_triComp_eq {c : B} {f : a ⟶ b} (hf : Bicategory.IsEquivalence f) {g : b ⟶ c}
    {p : a ⟶ t} {q : b ⟶ t} {r : c ⟶ t} (φ : f ≫ q ≅ p) (χ : (f ≫ g) ≫ r ≅ p) :
    ∃ ψ : g ≫ r ≅ q, triComp φ ψ = χ := by
  obtain ⟨f', ⟨u⟩, ⟨c₁⟩⟩ := hf
  let E := (Bicategory.Equivalence.mkOfAdjointifyCounit u c₁).precompEquivalence t
  let Φ : f ≫ g ≫ r ≅ f ≫ q := (α_ f g r).symm ≪≫ χ ≪≫ φ.symm
  have h : f ◁ (E.fullyFaithfulFunctor.preimageIso Φ).hom = Φ.hom :=
    E.fullyFaithfulFunctor.map_preimage Φ.hom
  refine ⟨E.fullyFaithfulFunctor.preimageIso Φ, Iso.ext ?_⟩
  rw [triComp, Iso.trans_hom, Iso.trans_hom, whiskerLeftIso_hom, h]
  simp [Φ]

/-- 2-morphisms that respect natural triangles over equivalences are natural. -/
theorem squareComm_of_respects {f g : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} {φ : f ≫ q ≅ p}
    {ψ : g ≫ q ≅ p} {f' g' : a' ⟶ b'} {p' : a' ⟶ t'} {q' : b' ⟶ t'} {φ' : f' ≫ q' ≅ p'}
    {ψ' : g' ≫ q' ≅ p'} {x : a ⟶ a'} {y : b ⟶ b'} {z : t ⟶ t'} {nf : x ≫ f' ≅ f ≫ y}
    {ng : x ≫ g' ≅ g ≫ y} {np : x ≫ p' ≅ p ≫ z} {nq : y ≫ q' ≅ q ≫ z} {σ : f ≅ g} {σ' : f' ≅ g'}
    (hq : Bicategory.IsEquivalence q') (h : Respects φ ψ σ.hom) (h' : Respects φ' ψ' σ'.hom)
    (hφ : SquareComm (pasteNat nf nq) np φ.hom φ'.hom)
    (hψ : SquareComm (pasteNat ng nq) np ψ.hom ψ'.hom) : SquareComm nf ng σ.hom σ'.hom := by
  obtain ⟨r, ⟨η⟩, -⟩ := hq
  refine SquareComm.of_whiskerRight nq η.symm ?_
  have e : σ.hom ▷ q = φ.hom ≫ ψ.inv := by
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have e' : σ'.hom ▷ q' = φ'.hom ≫ ψ'.inv := by
    rw [← h', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e, e']
  exact hφ.comp (hψ.inv ψ ψ')

/-- Every 2-morphism out of a composite is natural at identities. -/
theorem squareComm_id_comp {x : a ⟶ b} {y : b ⟶ t} {z : a ⟶ t} (e : x ≫ y ≅ z) :
    SquareComm (pasteNat (idNat x).symm (idNat y).symm) (idNat z).symm e.hom e.hom := by
  simp [SquareComm, idNat, pasteNat]

/-- The composite of natural triangles is natural. -/
theorem squareComm_triComp {c c' : B} {f : a ⟶ b} {g : b ⟶ c} {p : a ⟶ t} {q : b ⟶ t} {r : c ⟶ t}
    {φ : f ≫ q ≅ p} {ψ : g ≫ r ≅ q} {f' : a' ⟶ b'} {g' : b' ⟶ c'} {p' : a' ⟶ t'} {q' : b' ⟶ t'}
    {r' : c' ⟶ t'} {φ' : f' ≫ q' ≅ p'} {ψ' : g' ≫ r' ≅ q'} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'}
    {k : t ⟶ t'} {nf : x ≫ f' ≅ f ≫ y} {ng : y ≫ g' ≅ g ≫ z} {np : x ≫ p' ≅ p ≫ k}
    {nq : y ≫ q' ≅ q ≫ k} {nr : z ≫ r' ≅ r ≫ k}
    (h : SquareComm (pasteNat nf nq) np φ.hom φ'.hom)
    (h' : SquareComm (pasteNat ng nr) nq ψ.hom ψ'.hom) :
    SquareComm (pasteNat (pasteNat nf ng) nr) np (triComp φ ψ).hom (triComp φ' ψ').hom :=
  (SquareComm.associator_hom _ _ _).comp ((h'.whiskerLeft nf).comp h)

/-- A natural triangle followed by a natural 1-morphism is natural. -/
theorem squareComm_triPost {s s' : B} {f : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} {φ : f ≫ q ≅ p}
    {f' : a' ⟶ b'} {p' : a' ⟶ t'} {q' : b' ⟶ t'} {φ' : f' ≫ q' ≅ p'} {x : a ⟶ a'} {y : b ⟶ b'}
    {k : t ⟶ t'} {l : s ⟶ s'} {e : t ⟶ s} {e' : t' ⟶ s'} {nf : x ≫ f' ≅ f ≫ y}
    {np : x ≫ p' ≅ p ≫ k} {nq : y ≫ q' ≅ q ≫ k} (h : SquareComm (pasteNat nf nq) np φ.hom φ'.hom)
    (ne : k ≫ e' ≅ e ≫ l) :
    SquareComm (pasteNat nf (pasteNat nq ne)) (pasteNat np ne) (triPost φ e).hom
      (triPost φ' e').hom :=
  (SquareComm.associator_inv _ _ _).comp (h.whiskerRight ne)

/-- An invertible 2-morphism respects a triangle and the one that it carries it to. -/
theorem respects_symm_comp {f g : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} (σ : f ≅ g)
    (φ : f ≫ q ≅ p) : Respects φ (whiskerRightIso σ.symm q ≪≫ φ) σ.hom := by
  simp [Respects]

/-- The modification law of a triangle, in terms of triangles over the last object. -/
theorem respects_of_squareComm_triangle {c c' : B} {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c}
    {y' : b' ⟶ c'} {z : a ⟶ c} {z' : a' ⟶ c'} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {n : u ≫ x' ≅ x ≫ v} {m : v ≫ y' ≅ y ≫ w} {k : u ≫ z' ≅ z ≫ w} {σ : x ≫ y ≅ z}
    {σ' : x' ≫ y' ≅ z'} (h : SquareComm (pasteNat n m) k σ.hom σ'.hom) :
    Respects (triComp k σ') (triComp (triPost σ w) m) n.hom := by
  unfold SquareComm at h
  unfold Respects
  simp only [triComp, triPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, h]
  simp [pasteNat]

end Plain

section Post

variable {B : Type u} [Bicategory.{w, v} B] {a b c d e b' s t : B} {f₁ : a ⟶ b} {f₂ : b ⟶ c}
  {f₃ : c ⟶ d} {g₁ : a ⟶ e} {g₂ : e ⟶ c} {g₃ : e ⟶ b'} {g₄ : b' ⟶ d} {g₅ : e ⟶ d} {p₁ : a ⟶ t}
  {p₂ : b ⟶ t} {p₃ : c ⟶ t} {p₄ : d ⟶ t} {q₁ : e ⟶ t} {q₂ : b' ⟶ t} {φ₁ : f₁ ≫ p₂ ≅ p₁}
  {φ₂ : f₂ ≫ p₃ ≅ p₂} {φ₃ : f₃ ≫ p₄ ≅ p₃} {ψ₁ : g₁ ≫ q₁ ≅ p₁} {ψ₂ : g₂ ≫ p₃ ≅ q₁}
  {ψ₃ : g₃ ≫ q₂ ≅ q₁} {ψ₄ : g₄ ≫ p₄ ≅ q₂} {ψ₅ : g₅ ≫ p₄ ≅ q₁}

/-- A square that respects triangles, followed by a 1-morphism. -/
theorem respects_post_square {σ : f₁ ≫ f₂ ⟶ g₁ ≫ g₂}
    (h : Respects (triComp φ₁ φ₂) (triComp ψ₁ ψ₂) σ) (k : t ⟶ s) :
    Respects (triComp (triPost φ₁ k) (triPost φ₂ k)) (triComp (triPost ψ₁ k) (triPost ψ₂ k)) σ := by
  rw [← triPost_triComp, ← triPost_triComp]
  exact h.post k

/-- A pentagon that respects triangles, followed by a 1-morphism. -/
theorem respects_post_pentagon {σ : f₁ ≫ f₂ ≫ f₃ ⟶ g₁ ≫ g₅}
    (h : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ ψ₅) σ) (k : t ⟶ s) :
    Respects (triComp (triPost φ₁ k) (triComp (triPost φ₂ k) (triPost φ₃ k)))
      (triComp (triPost ψ₁ k) (triPost ψ₅ k)) σ := by
  rw [← triPost_triComp, ← triPost_triComp, ← triPost_triComp]
  exact h.post k

/-- A hexagon that respects triangles, followed by a 1-morphism. -/
theorem respects_post_hexagon {σ : f₁ ≫ f₂ ≫ f₃ ⟶ g₁ ≫ g₃ ≫ g₄}
    (h : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ (triComp ψ₃ ψ₄)) σ) (k : t ⟶ s) :
    Respects (triComp (triPost φ₁ k) (triComp (triPost φ₂ k) (triPost φ₃ k)))
      (triComp (triPost ψ₁ k) (triComp (triPost ψ₃ k) (triPost ψ₄ k))) σ := by
  rw [← triPost_triComp, ← triPost_triComp, ← triPost_triComp, ← triPost_triComp]
  exact h.post k

end Post

section Prism

variable {B : Type u} [Bicategory.{w, v} B] {a b c d e s t : B} {x₁ : a ⟶ b} {x₂ : b ⟶ c}
  {x₃ : c ⟶ d} {y₁ : a ⟶ e} {y₂ : e ⟶ d} {π : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂} {k : s ⟶ t} {p₁ : a ⟶ s}
  {p₂ : b ⟶ s} {p₃ : c ⟶ s} {p₄ : d ⟶ t} {p₅ p₅' : e ⟶ t} {φ₁ : x₁ ≫ p₂ ≅ p₁} {φ₂ : x₂ ≫ p₃ ≅ p₂}
  {φ₃ : x₃ ≫ p₄ ≅ p₃ ≫ k} {n₁ : p₁ ≫ k ≅ y₁ ≫ p₅'} {i : p₅' ≅ p₅} {ψ₂ : y₂ ≫ p₄ ≅ p₅}

/-- The first unit equation over plain cells gives a 2-morphism that respects triangles. -/
theorem respects_of_prism₁
    (h : φ₁.inv ▷ k ⊗≫ x₁ ◁ φ₂.inv ▷ k ⊗≫ (x₁ ≫ x₂) ◁ φ₃.inv ⊗≫ 𝟙 (x₁ ≫ x₂ ≫ x₃ ≫ p₄) =
      n₁.hom ⊗≫ y₁ ◁ (i.hom ≫ ψ₂.inv) ⊗≫ π.inv ▷ p₄ ⊗≫ 𝟙 (x₁ ≫ x₂ ≫ x₃ ≫ p₄)) :
    Respects (triComp (triPost φ₁ k) (triComp (triPost φ₂ k) φ₃))
      (triComp (n₁ ≪≫ whiskerLeftIso y₁ i).symm ψ₂) π.hom := by
  have h' : triComp (triPost φ₁ k) (triComp (triPost φ₂ k) φ₃) =
      whiskerRightIso π p₄ ≪≫ triComp (n₁ ≪≫ whiskerLeftIso y₁ i).symm ψ₂ := by
    refine Iso.symm_eq_iff.1 (Iso.ext ?_)
    rw [Iso.symm_hom, Iso.symm_hom]
    calc
      _ = (φ₁.inv ▷ k ⊗≫ x₁ ◁ φ₂.inv ▷ k ⊗≫ (x₁ ≫ x₂) ◁ φ₃.inv ⊗≫
            𝟙 (x₁ ≫ x₂ ≫ x₃ ≫ p₄)) ⊗≫ 𝟙 _ := by
        simp only [triComp, triPost, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
          whiskerRightIso_inv]
        bicategory
      _ = _ := by
        rw [h]
        simp only [triComp, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerLeftIso_inv,
          whiskerLeftIso_hom, whiskerRightIso_inv]
        bicategory
  exact (congrArg Iso.hom h').symm

end Prism

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

variable (S) in
/-- The tensor of natural triangles is natural. -/
theorem squareComm_tensorTri {b c d b₁ c₁ d₁ b' c' d' b₁' c₁' d₁' : M} {f : b ⟶ c} {q : c ⟶ d}
    {p : b ⟶ d} {θ : f ≫ q ≅ p} {f₁ : b₁ ⟶ c₁} {q₁ : c₁ ⟶ d₁} {p₁ : b₁ ⟶ d₁} {θ₁ : f₁ ≫ q₁ ≅ p₁}
    {f' : b' ⟶ c'} {q' : c' ⟶ d'} {p' : b' ⟶ d'} {θ' : f' ≫ q' ≅ p'} {f₁' : b₁' ⟶ c₁'}
    {q₁' : c₁' ⟶ d₁'} {p₁' : b₁' ⟶ d₁'} {θ₁' : f₁' ≫ q₁' ≅ p₁'} {x : b ⟶ b₁} {y : c ⟶ c₁}
    {z : d ⟶ d₁} {x' : b' ⟶ b₁'} {y' : c' ⟶ c₁'} {z' : d' ⟶ d₁'} {nf : x ≫ f₁ ≅ f ≫ y}
    {nq : y ≫ q₁ ≅ q ≫ z} {np : x ≫ p₁ ≅ p ≫ z} {nf' : x' ≫ f₁' ≅ f' ≫ y'}
    {nq' : y' ≫ q₁' ≅ q' ≫ z'} {np' : x' ≫ p₁' ≅ p' ≫ z'}
    (h : SquareComm (pasteNat nf nq) np θ.hom θ₁.hom)
    (h' : SquareComm (pasteNat nf' nq') np' θ'.hom θ₁'.hom) :
    SquareComm (pasteNat (S.tensorNat nf nf') (S.tensorNat nq nq')) (S.tensorNat np np')
      (tensorTri S θ θ').hom (tensorTri S θ₁ θ₁').hom :=
  (S.tensorator_squareComm _ _ _ _).comp (S.tensorHomIso_squareComm h h')

/-- The unit equation for `I, B, C, D`. -/
theorem unitPrism₁_respects {U : TensorUnit S} {ν : TwoUnitors U} {π : Pentagonator S}
    (h : ν.UnitPrism₁ π) (B C D : M) :
    Respects
      (triComp (triPost (tensorTri S (ν.leftApp B C) (λ_ (𝟙 D))) (S.assocApp B C D))
        (triComp (triPost (ν.leftApp (S.tensorObj B C) D) (S.assocApp B C D))
          (U.lNat (S.assocApp B C D))))
      (triComp (firstNat S (U.lApp B) C D).symm (ν.leftApp B (S.tensorObj C D)))
      (π.app U.unit B C D).hom :=
  respects_of_prism₁ (h B C D)

end FurtherProofs.EmergentFermions
