/-
Homomorphisms of the vectors at the vertices of fixed maps.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.ActionFibres
import Canon.Lemmas.GromovWitten.BehrendFantechi.SideFibres

/-!
# Homomorphisms of the vectors at the vertices

Let the multiplicative group act on curve bundles at the vertices of a graph of fixed stable maps.
The families of vectors at the vertices are representations of the torus, and they are the fibres of
a torus bundle.

## Main definitions

* `GromovWitten.FixedMaps.vertexVectors`: the representations.
* `GromovWitten.FixedMaps.vertexHom`: homomorphisms from linear maps at every vertex.
* `GromovWitten.FixedMaps.NaturalRepresentation.Hom.toSides`,
  `GromovWitten.FixedMaps.NaturalRepresentation.Hom.ofSides`: homomorphisms to the fibres of the
  torus bundle and from them.

## Main results

* `GromovWitten.FixedMaps.exact_ofSides`: exact sequences.
-/

open Function StableMappingClass.Moduli GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten

/-- The generator of the scalars on a vector of one weight. -/
theorem CurveBundle.generator_dilation {g n : ℕ} {ι : Type} [Fintype ι] {w : ι → ℕ}
    {V : CurveBundle g n w} {C : StableNodalCurve g n} {m : ℤ} {x : V.fibre C} {l : ℕ}
    (hx : ∀ t, V.dilate C t x = t ^ l • x) :
    (TorusAction.dilation V m).generator C x = ((m : ℂ) * l) • x := by
  refine (TorusAction.generator_of_act (j := m * l) fun t => (hx _).trans ?_).trans ?_
  · rw [zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  · push_cast
    rfl

namespace FixedMaps

open CurveBundle

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {ι ι' : Fin a ⊕ Fin b → Type} [∀ v, Fintype (ι v)] [∀ v, Fintype (ι' v)] {w : ∀ v, ι v → ℕ}
  {w' : ∀ v, ι' v → ℕ} {V : ∀ v, CurveBundle (Γ.genus v) (numPoints Γ m v) (w v)}
  {V' : ∀ v, CurveBundle (Γ.genus v) (numPoints Γ m v) (w' v)} {k : ∀ v, ι v → ℤ}
  {k' : ∀ v, ι' v → ℤ} (A : ∀ v, (V v).TorusAction (k v)) (A' : ∀ v, (V' v).TorusAction (k' v))

/-- **The families of vectors at the vertices** as representations of the torus. -/
def vertexVectors : NaturalRepresentation Γ m where
  space D := ∀ v, (V v).fibre (D.part v)
  action D := .pi fun v => (A v).generator (D.part v) ∘ₗ .proj v
  map I := .pi fun v => ((V v).map (I.part v) (I.isNodalIso v)).toLinearMap ∘ₗ .proj v
  map_action I x := funext fun v =>
    TorusAction.map_generator (fun t y => (A v).map_act (I.part v) (I.isNodalIso v) t y) (x v)
  TendsTo h x x₀ := ∀ v, (V v).TendsToVector (h v) (fun k => x k v) (x₀ v)

/-- Linear maps of the vectors at every vertex are a homomorphism. -/
def vertexHom (φ : ∀ v C, (V v).fibre C →ₗ[ℂ] (V' v).fibre C)
    (hφ : ∀ v C t x, φ v C ((A v).act C t x) = (A' v).act C t (φ v C x))
    (hmap : ∀ v {C C'} (e : RiemannSurface.Biholomorph C.carrier C'.carrier)
      (he : IsNodalIso C C' e) x, φ v C' ((V v).map e he x) = (V' v).map e he (φ v C x))
    (htendsTo : ∀ v {C} {D : ℕ → StableNodalCurve _ _} {h : ∀ k, C.carrier → (D k).carrier},
      IsNearLimit C D h → ∀ {x x₀}, (V v).TendsToVector h x x₀ →
        (V' v).TendsToVector h (fun k => φ v (D k) (x k)) (φ v C x₀)) :
    (vertexVectors A).Hom (vertexVectors A') where
  toFun D := .pi fun v => φ v (D.part v) ∘ₗ .proj v
  isHom := ⟨fun _ x => funext fun v => TorusAction.map_generator (hφ v _) (x v),
    fun I x => funext fun v => hmap v _ (I.isNodalIso v) (x v),
    fun H _ _ hx v => htendsTo v (H v) (hx v)⟩

variable {A A'} {E : NaturalRepresentation Γ m}

/-- A homomorphism to the vectors at the vertices, as one to the fibres of their bundle. -/
def NaturalRepresentation.Hom.toSides (f : E.Hom (vertexVectors A)) :
    E.Hom (sidesBundle A).representation where
  toFun D := (sidesEquiv A D.part).symm.toLinearMap ∘ₗ f D
  isHom := by
    have h D x v : sidesEquiv A D.part ((sidesEquiv A D.part).symm (f D x)) v = f D x v :=
      congrFun (LinearEquiv.apply_symm_apply _ _) v
    refine ⟨fun D x => (LinearEquiv.symm_apply_eq _).2 (funext fun v => ?_),
      fun I x => (LinearEquiv.symm_apply_eq _).2 (funext fun v => ?_),
      fun H x x₀ hx => (tendsToVector_sidesEquiv_iff A).2 fun v => ?_⟩
    · exact (congrFun (f.isHom.action D x) v).trans ((congrArg ((A v).generator _)
        (h D x v).symm).trans (sidesEquiv_torusAction A _ v).symm)
    · exact (congrFun (f.isHom.map I x) v).trans ((congrArg ((V v).map _ (I.isNodalIso v))
        (h _ x v).symm).trans (sidesEquiv_map A I.isNodalIso _ v).symm)
    · have h1 := f.isHom.tendsTo H hx v
      simp only [← h] at h1
      exact h1

/-- A homomorphism from the vectors at the vertices, as one from the fibres of their bundle. -/
def NaturalRepresentation.Hom.ofSides (f : (vertexVectors A).Hom E) :
    (sidesBundle A).representation.Hom E where
  toFun D := f D ∘ₗ (sidesEquiv A D.part).toLinearMap
  isHom := {
    action := fun D x => (congrArg (f D) (funext fun v => sidesEquiv_torusAction A x v)).trans
      (f.isHom.action D _)
    map := fun I x => (congrArg (f _) (funext fun v => sidesEquiv_map A I.isNodalIso x v)).trans
      (f.isHom.map I _)
    tendsTo := fun H _ _ hx => f.isHom.tendsTo H ((tendsToVector_sidesEquiv_iff A).1 hx) }

/-! ### Exact sequences -/

variable {D : AssembledMap Γ m} {E' E'' : NaturalRepresentation Γ m} {S : E.Hom (vertexVectors A)}
  {F : (vertexVectors A).Hom (vertexVectors A')} {P : (vertexVectors A).Hom E'}
  {Q : (vertexVectors A').Hom E''} {c : E'.space D →ₗ[ℂ] E''.space D}

/-- A map is followed by `S` in an exact sequence also for the fibres of the torus bundle. -/
theorem NaturalRepresentation.Hom.exact_toSides {α : Type*} {f : α → E.space D}
    (h : Exact f (S D)) : Exact f (S.toSides D) :=
  fun x => (LinearEquiv.map_eq_zero_iff (sidesEquiv A D.part).symm).trans (h x)

/-- **An exact sequence** for the vectors at the vertices is one for the fibres of their bundles. -/
theorem exact_ofSides (h : Exact (S D) ((F D).prod (P D)) ∧
      Exact ((F D).prod (P D)) ((Q D).coprod c)) :
    Exact (S.toSides D) ((F.ofSides.toSides D).prod (P.ofSides D)) ∧
      Exact ((F.ofSides.toSides D).prod (P.ofSides D)) ((Q.ofSides D).coprod c) := by
  refine ⟨fun y => Iff.trans ?_ ((h.1 (sidesEquiv A _ y)).trans (exists_congr fun x => ?_)),
    fun o => Iff.trans (h.2 (sidesEquiv A' _ o.1, o.2))
      ((sidesEquiv A _).surjective.exists.trans (exists_congr fun y => ?_))⟩
  · refine Prod.ext_iff.trans (Iff.trans ?_ Prod.ext_iff.symm)
    exact and_congr_left' (sidesEquiv A' _).symm.map_eq_zero_iff
  · exact (LinearEquiv.symm_apply_eq _).symm
  · refine Prod.ext_iff.trans (Iff.trans ?_ Prod.ext_iff.symm)
    exact and_congr_left' (LinearEquiv.symm_apply_eq _).symm

/-- The last map of the sequence is surjective if it is so on the vectors at the vertices. -/
theorem surjective_ofSides (h : Surjective (Q D)) : Surjective ((Q.ofSides D).coprod c) := by
  intro x
  obtain ⟨o, rfl⟩ := h x
  exact ⟨((sidesEquiv A' _).symm o, 0), (congrArg₂ (· + ·)
    (congrArg (Q D) ((sidesEquiv A' _).apply_symm_apply o)) (map_zero c)).trans (add_zero _)⟩

end FixedMaps

end GromovWitten
