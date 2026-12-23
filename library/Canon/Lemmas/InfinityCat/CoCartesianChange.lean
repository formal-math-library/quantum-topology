import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.KanExtension.GlueFamily

/-!
# Changing a map along a homotopy on a part

Let `p : X ⟶ S` be a coCartesian fibration.  A map `B ⟶ X` is changed on a part `T` of `B` along a
homotopy over `S` with coCartesian components, without changing it on a part `N` on which the
homotopy is constant.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_change`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S B T : SSet.{u}}

/-- **Changing a map along a homotopy on a part.**  Edges with coCartesian values keep this
property. -/
theorem IsCoCartesianFibration.exists_change [Quasicategory S] {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) (N : B.Subcomplex) (φ : T ⟶ B)
    (hφ : ∀ d, Function.Injective (φ.app d)) (F₀ : B ⟶ X) (k : Δ[1] ⊗ T ⟶ X)
    (hk₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫ k = φ ≫ F₀)
    (hkp : k ≫ p = snd _ _ ≫ φ ≫ F₀ ≫ p)
    (hkN : ∀ d (x : (Δ[1] ⊗ T : SSet.{u}).obj d), φ.app d x.2 ∈ N.obj d →
      k.app d x = F₀.app d (φ.app d x.2))
    (hk : ∀ t, IsCoCartesianEdge p
      (k.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _), T.σ 0 t))) :
    ∃ F : B ⟶ X, F ≫ p = F₀ ≫ p ∧ N.ι ≫ F = N.ι ≫ F₀ ∧
      φ ≫ F = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 T) ≫ k ∧
      ∀ e, IsCoCartesianEdge p (F₀.app (op ⦋1⦌) e) → IsCoCartesianEdge p (F.app (op ⦋1⦌) e) := by
  have hcomp : ∀ {K : SSet.{u}} (l : Δ[1] ⊗ K ⟶ X) (k : K _⦋0⦌), SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (SSet.const k) ≫ l) = l.app _ (stdSimplex.objEquiv.symm (𝟙 _), K.σ 0 k) :=
    fun l k => (SSet.yonedaEquiv_comp _ l).trans (congrArg (l.app _) (yonedaEquiv_lift_id_const k))
  let A : (Δ[1] ⊗ B : SSet.{u}).Subcomplex := N.preimage (snd _ _)
  let ψ : Δ[1] ⊗ T ⟶ Δ[1] ⊗ B := Δ[1] ◁ φ
  obtain ⟨g, hgA, hgk, hgp⟩ := exists_glue_family A (fun _ : Unit => ψ) (A.ι ≫ snd _ _ ≫ F₀)
    (fun _ => k) p (snd _ _ ≫ F₀ ≫ p) (by simp only [Category.assoc]) (fun _ => hkp)
    (fun _ d x hx => hkN d x hx) (fun _ _ d x x' _ h => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (show (x.1, φ.app d x.2) = (x'.1, φ.app d x'.2) from h)
      exact congrArg (Sigma.mk ()) (Prod.ext h₁ (hφ d h₂)))
  let M := N ⊔ Subcomplex.range φ
  have hle : Subcomplex.range (Δ[1] ◁ M.ι) ≤ A ⊔ ⨆ _ : Unit, Subcomplex.range ψ := by
    rintro d _ ⟨⟨s, b, hb | ⟨t, rfl⟩⟩, rfl⟩
    · exact Or.inl hb
    · have hr : (s, φ.app d t) ∈ (Subcomplex.range ψ).obj d := ⟨(s, t), rfl⟩
      exact Or.inr (le_iSup (fun _ : Unit => Subcomplex.range ψ) () d hr)
  let G : Δ[1] ⊗ (M : SSet.{u}) ⟶ X := Subcomplex.lift (Δ[1] ◁ M.ι) hle ≫ g
  have hGN : ∀ d (s : (Δ[1] : SSet.{u}).obj d) b (hb : b ∈ N.obj d),
      G.app d (s, ⟨b, Or.inl hb⟩) = F₀.app d b := fun d s b hb =>
    congrArg (fun φ => φ.app d ⟨(s, b), hb⟩) hgA
  have hGk : ∀ d (s : (Δ[1] : SSet.{u}).obj d) (t : T.obj d),
      G.app d (s, ⟨φ.app d t, Or.inr ⟨t, rfl⟩⟩) = k.app d (s, t) := fun d s t =>
    congrArg (fun φ => φ.app d (s, t)) (hgk ())
  obtain ⟨l, hlp, hlG, hl₀, hle⟩ := hp.exists_transport_of_mono M.ι F₀ (snd _ _ ≫ F₀ ≫ p) G
    (by rw [lift_snd_assoc, Category.id_comp])
    (by rw [Category.assoc, hgp]; rfl)
    (by
      ext d ⟨b, hb | ⟨t, rfl⟩⟩
      · exact hGN d _ b hb
      · exact (hGk d _ t).trans (congrArg (fun φ => φ.app d t) hk₀))
    (by
      rintro ⟨b, hb | ⟨t, rfl⟩⟩
      · exact (congrArg (IsCoCartesianEdge p) ((hcomp G _).trans (hGN _ _ _ (N.map _ hb)))).mpr
          (isCoCartesianEdge_app_σ hp.1 F₀ b)
      · refine (congrArg (IsCoCartesianEdge p) ?_).mp (hk t)
        refine (hGk _ _ _).symm.trans (Eq.trans ?_ (hcomp G _).symm)
        exact congrArg (fun z => G.app _ (_, z)) (Subtype.ext (σ_naturality_apply φ 0 t)))
  have hl : ∀ d s (m : (M : SSet.{u}).obj d), l.app d (s, m.1) = G.app d (s, m) := fun d s m =>
    congrArg (fun φ : Δ[1] ⊗ (M : SSet.{u}) ⟶ X => φ.app d (s, m)) hlG
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ l, ?_, ?_, ?_, fun e he => ?_⟩
  · rw [Category.assoc, hlp, lift_snd_assoc, Category.id_comp]
  · ext d ⟨b, hb⟩
    exact (hl d _ ⟨b, Or.inl hb⟩).trans (hGN d _ b hb)
  · ext d t
    exact (hl d _ ⟨_, Or.inr ⟨t, rfl⟩⟩).trans (hGk d _ t)
  · have hi : ∀ i : Fin 2, (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 B) ≫ l).app _ e =
        l.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i), e) := fun i =>
      congrArg (fun z => l.app (op ⦋1⦌) (z, e))
        (const_app_one (A := B) (K := Δ[1]) (stdSimplex.obj₀Equiv.symm i) e)
    rw [hi]
    refine isCoCartesianEdge_end_one hp.1 l e (fun i => (congrArg _ (hcomp l _)).mp (hle _)) ?_
    rwa [← hi, hl₀]

end InfinityCat
