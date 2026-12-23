import Canon.Lemmas.GeometricCanonicalBasis.FlagFrameAction
import Canon.Lemmas.GeometricCanonicalBasis.FlagMorphisms
import Canon.Lemmas.GeometricCanonicalBasis.FlagPoints

/-!
# The action of the general linear groups on the variety of stable flags

A family of automorphisms of the spaces at the vertices acts on the space of representations by
conjugation, and on the variety of representations with a stable flag compatibly with that.
-/

universe u

open CategoryTheory AlgebraicGeometry Matrix

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {m : ℕ} {d : I → ℕ}
  {ν : Fin m → I → ℕ} {T T' : Scheme.{u}}

/-- Automorphisms of the spaces at the vertices as frames over a scheme with a map to `Spec k`. -/
noncomputable def constantFrames (s : T ⟶ Spec (.of k)) (g : ∀ i, GL (Fin (d i)) k) (i : I) :
    GL (Fin (d i)) Γ(T, ⊤) :=
  GeneralLinearGroup.map ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom (g i)

/-- Constant frames pull back to constant frames. -/
theorem map_constantFrames (f : T' ⟶ T) (s : T ⟶ Spec (.of k)) (g : ∀ i, GL (Fin (d i)) k)
    (i : I) : GeneralLinearGroup.map f.appTop.hom (constantFrames s g i) =
      constantFrames (f ≫ s) g i := by
  rw [constantFrames, constantFrames, ← GeneralLinearGroup.map_comp_apply, Scheme.Hom.comp_appTop]
  rfl

/-- The constant frames of a product are the products of the constant frames. -/
theorem constantFrames_mul (s : T ⟶ Spec (.of k)) (g h : ∀ i, GL (Fin (d i)) k) :
    constantFrames s (g * h) = constantFrames s g * constantFrames s h :=
  funext fun _ => map_mul _ _ _

/-- The constant frames of the identity are the identity. -/
theorem constantFrames_one (s : T ⟶ Spec (.of k)) :
    constantFrames s (1 : ∀ i, GL (Fin (d i)) k) = 1 :=
  funext fun _ => map_one _

/-- The automorphism of the space of representations that conjugates all matrices. -/
noncomputable def repConj (g : ∀ i, GL (Fin (d i)) k) :
    repSpace out inn k d ⟶ repSpace out inn k d :=
  repAct (constantFrames (repSpace out inn k d ↘ Spec (.of k)) g) (𝟙 _)

/-- Conjugating a family of representations by constant frames is composing it with `repConj`. -/
theorem comp_repConj (g : ∀ i, GL (Fin (d i)) k) (x : T ⟶ repSpace out inn k d) :
    x ≫ repConj g =
      repAct (constantFrames (x ≫ (repSpace out inn k d ↘ Spec (.of k))) g) x := by
  rw [repConj, comp_repAct, Category.comp_id]
  exact congrArg (repAct · x) (funext (map_constantFrames x _ g))

/-- Conjugation is a morphism over `Spec k`. -/
theorem repConj_over (g : ∀ i, GL (Fin (d i)) k) :
    repConj (out := out) (inn := inn) g ≫ (repSpace out inn k d ↘ Spec (.of k)) =
      repSpace out inn k d ↘ Spec (.of k) :=
  (repAct_over _ _).trans (Category.id_comp _)

/-- Conjugating by `g` and then by `h` is conjugating by `h * g`. -/
theorem repConj_comp (g h : ∀ i, GL (Fin (d i)) k) :
    repConj (out := out) (inn := inn) g ≫ repConj h = repConj (h * g) := by
  rw [comp_repConj, repConj_over, repConj, ← repAct_mul, ← constantFrames_mul, repConj]

/-- Conjugating by the identity changes nothing. -/
theorem repConj_one : repConj (out := out) (inn := inn) (1 : ∀ i, GL (Fin (d i)) k) = 𝟙 _ := by
  rw [repConj, constantFrames_one, repAct_one]

/-- The automorphisms of the spaces at the vertices act on the space of representations. -/
noncomputable def repConjIso (g : ∀ i, GL (Fin (d i)) k) :
    repSpace out inn k d ≅ repSpace out inn k d where
  hom := repConj g
  inv := repConj g⁻¹
  hom_inv_id := by rw [repConj_comp, inv_mul_cancel, repConj_one]
  inv_hom_id := by rw [repConj_comp, mul_inv_cancel, repConj_one]

/-- The matrices of a representation over an extension `K` of `k` are conjugated. -/
theorem fieldMatrix_comp_repConj {K : Type u} [Field K] [Algebra k K]
    (g : ∀ i, GL (Fin (d i)) k) {x : Spec (.of K) ⟶ repSpace out inn k d}
    (hx : x ≫ (repSpace out inn k d ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k K))) (h : Ω) :
    fieldMatrix (x ≫ repConj g) h = (g (inn h)).1.map (algebraMap k K) * fieldMatrix x h *
      (g (out h))⁻¹.1.map (algebraMap k K) := by
  have hg {n : ℕ} (g : GL (Fin n) k) : (GeneralLinearGroup.map ((Scheme.ΓSpecIso (.of k)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap k K))).appTop).hom g).1.map
        (Scheme.ΓSpecIso (.of K)).hom.hom = g.1.map (algebraMap k K) := by
    ext a b
    exact congrArg (fun f : CommRingCat.of k ⟶ .of K => f.hom (g.1 a b))
      (by rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc] :
        ((Scheme.ΓSpecIso (.of k)).inv ≫
          (Spec.map (CommRingCat.ofHom (algebraMap k K))).appTop) ≫
            (Scheme.ΓSpecIso (.of K)).hom = CommRingCat.ofHom (algebraMap k K))
  rw [fieldMatrix, comp_repConj, hx, pointMatrix_repAct, Matrix.map_mul, Matrix.map_mul,
    constantFrames, constantFrames, ← map_inv, hg, hg]
  rfl

variable [Finite I]

/-- The variety of stable flags has an automorphism over that of the space of representations. -/
theorem exists_iso_comp_flagMap (g : ∀ i, GL (Fin (d i)) k) :
    ∃ α : flagScheme out inn k d ν ≅ flagScheme out inn k d ν,
      α.hom ≫ flagMap out inn k d ν = flagMap out inn k d ν ≫ repConj g := by
  let s := flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k))
  have h (g : ∀ i, GL (Fin (d i)) k) : ∃ f : flagScheme out inn k d ν ⟶ flagScheme out inn k d ν,
      f ≫ flagMap out inn k d ν = flagMap out inn k d ν ≫ repConj g ∧
      ∀ i, flagPoint f i = (flagPoint (𝟙 _) i).act (constantFrames s g i) := by
    obtain ⟨f, hf, hV⟩ := ((isStableFlag_flagPoint (𝟙 (flagScheme out inn k d ν))).act
      (constantFrames s g)).exists_flagPoint_eq
    exact ⟨f, by rw [hf, Category.id_comp, comp_repConj], congrFun hV⟩
  choose α hα hV using h
  have hαα (g g' : ∀ i, GL (Fin (d i)) k) (hg : g' * g = 1) : α g ≫ α g' = 𝟙 _ := by
    refine hom_flagScheme_ext ?_ fun i => ?_
    · rw [Category.assoc, hα, ← Category.assoc, hα, Category.assoc, repConj_comp, hg, repConj_one,
        Category.comp_id, Category.id_comp]
    · have hs : α g ≫ s = s := by rw [← Category.assoc, hα, Category.assoc, repConj_over]
      rw [flagPoint_comp, hV, BundleFlag.act_pullback, ← flagPoint_comp, Category.comp_id, hV,
        map_constantFrames, hs, ← BundleFlag.act_mul, ← Pi.mul_apply, ← constantFrames_mul, hg,
        constantFrames_one, Pi.one_apply, BundleFlag.act_one]
  exact ⟨⟨α g, α g⁻¹, hαα _ _ (inv_mul_cancel g), hαα _ _ (mul_inv_cancel g)⟩, hα g⟩

end ComparisonTheorems.GeometricCanonicalBasis
