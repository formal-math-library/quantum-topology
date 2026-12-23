/-
Tables of tetrahedra and tetrahedra with named faces.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.NamedFaces.Names

/-!
# Tables of tetrahedra

The glued space of a table is that of tetrahedra with named faces, when the faces that the table
glues have one name.

## Main results

* `FurtherProofs.HaydenSundberg.NamedTetra.IsTable.nonempty_homeomorph`
-/

noncomputable section

open Set Topology

namespace FurtherProofs.HaydenSundberg.NamedTetra

open Canon.GluedTetrahedra (Table Point Closed Space corner target across isIdeal idealSet)

/-- The tetrahedra of a table are those in slots, and glued faces have one name. -/
structure IsTable (A : Table) (f : Slots) (σ : ℕ → ℕ) (T : ℕ → NamedTetra) : Prop where
  pos : 0 < A.length
  slot : ∀ i < A.length, f (σ i) = some (T i)
  injOn : ∀ i < A.length, ∀ j < A.length, σ i = σ j → i = j
  live : ∀ j, ∀ X ∈ f j, ∃ i < A.length, σ i = j
  lt : ∀ i < A.length, ∀ a, target A i a < A.length
  ne : ∀ i < A.length, ∀ a, target A i a = i → across A i a a ≠ a
  name : ∀ i < A.length, ∀ a, (T (target A i a)).name (across A i a a) = (T i).name a
  order : ∀ i < A.length, ∀ a t,
    (T (target A i a)).order (across A i a a) t = across A i a ((T i).order a t)
  ideal : ∀ i < A.length, ∀ a, (T i).ideal a = isIdeal A i a

namespace IsTable

variable {A : Table} {f : Slots} {σ : ℕ → ℕ} {T : ℕ → NamedTetra} {N : ℕ} (h : IsTable A f σ T)
  (hf : IsNamed f N)
include h hf

theorem exists_map : ∃ Φ : Closed A → Quot (Glue f), Continuous Φ ∧
    ∀ i w, Φ (Quot.mk (Canon.GluedTetrahedra.Glue A) (i, w)) = cls f (σ i) w := by
  refine ⟨Quot.lift (fun q => cls f (σ q.1) q.2) ?_, continuous_quot_lift _
    (continuous_prod_of_discrete_left.2 fun i =>
      continuous_quot_mk.comp (Continuous.prodMk_right (σ i))), fun i w => rfl⟩
  rintro ⟨i, w⟩ ⟨j, y⟩ ⟨a, h0, hj, hw⟩
  refine Quot.sound ⟨_, h.slot i i.2, _, h.slot j j.2, a, across A i a a, ?_, ?_, fun t => ?_⟩
  · rw [hj]
    exact (h.name i i.2 a).symm
  · rwa [hf.last _ _ (h.slot i i.2)]
  · show w.1 _ = y.1 _
    rw [hj, h.order i i.2 a t]
    exact (hw _).symm

theorem exists_inverse : ∃ Ψ : Quot (Glue f) → Closed A, Continuous Ψ ∧
    ∀ (i : Fin A.length) w, Ψ (cls f (σ i) w) = Quot.mk (Canon.GluedTetrahedra.Glue A) (i, w) := by
  have hF : ∀ j, ∃ F : stdSimplex ℝ (Fin 4) → Closed A, Continuous F ∧
      ∀ i : Fin A.length, σ i = j → ∀ w, F w = Quot.mk _ (i, w) := fun j => by
    by_cases hj : ∃ i : Fin A.length, σ i = j
    · obtain ⟨i, rfl⟩ := hj
      refine ⟨fun w => Quot.mk _ (i, w), continuous_quot_mk.comp (Continuous.prodMk_right i),
        fun i' e w => ?_⟩
      rw [Fin.ext (h.injOn i' i'.2 i i.2 e)]
    · push Not at hj
      exact ⟨fun _ => Quot.mk _ (⟨0, h.pos⟩, corner 0), continuous_const,
        fun i e => absurd e (hj i)⟩
  choose F hFc hF using hF
  refine ⟨Quot.lift (fun q => F q.1 q.2) ?_, continuous_quot_lift _
    (continuous_prod_of_discrete_left.2 hFc), fun i w => hF _ i rfl w⟩
  rintro ⟨j, w⟩ ⟨k, y⟩ ⟨X, hX, Y, hY, a, c, hn, h0, hw⟩
  obtain ⟨i, hi, rfl⟩ := h.live j X hX
  obtain ⟨i', hi', rfl⟩ := h.live k Y hY
  obtain rfl : T i = X := Option.some_inj.1 ((h.slot i hi).symm.trans hX)
  obtain rfl : T i' = Y := Option.some_inj.1 ((h.slot i' hi').symm.trans hY)
  show F (σ i) w = F (σ i') y
  rw [hF _ ⟨i, hi⟩ rfl, hF _ ⟨i', hi'⟩ rfl]
  rcases hf.twice _ _ hX a _ _ (h.slot _ (h.lt i hi a)) (across A i a a) _ _ hY c
    (h.name i hi a).symm hn with e | e | e
  · exact absurd e.2.symm (h.ne i hi a (h.injOn _ hi _ (h.lt i hi a) e.1).symm)
  · obtain rfl := h.injOn _ hi _ hi' e.1
    obtain rfl := e.2
    refine congrArg _ (Prod.ext rfl (Subtype.ext (funext fun b => ?_)))
    obtain ⟨t, rfl⟩ := ((T i).order a).surjective b
    exact hw t
  · have e1 := h.injOn _ (h.lt i hi a) _ hi' e.1
    refine Quot.sound ⟨a, by rwa [hf.last _ _ hX] at h0, e1.symm, fun b => ?_⟩
    obtain ⟨t, rfl⟩ := ((T i).order a).surjective b
    show y.1 (across A i a _) = w.1 _
    rw [← h.order i hi, e1, e.2]
    exact (hw t).symm

theorem nonempty_homeomorph : Nonempty (Space A ≃ₜ space f) := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := h.exists_map hf
  obtain ⟨Ψ, hΨ, hΨ'⟩ := h.exists_inverse hf
  have hlive : ∀ i X, X ∈ f i → ∃ j : Fin A.length, σ j = i ∧ X = T j := fun i X hX => by
    obtain ⟨j, hj, rfl⟩ := h.live i X hX
    exact ⟨⟨j, hj⟩, rfl, Option.some_inj.1 (hX.symm.trans (h.slot j hj))⟩
  have hΨΦ : ∀ x, Ψ (Φ x) = x := by
    rintro ⟨i, w⟩
    rw [hΦ', hΨ']
  have hΦΨ : ∀ x ∈ space f, Φ (Ψ x) = x := by
    rintro _ ⟨⟨i, w, hi, rfl⟩, -⟩
    obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 hi
    obtain ⟨j, rfl, -⟩ := hlive i X hX
    rw [hΨ', hΦ']
  have h1 : ∀ x ∈ (idealSet A)ᶜ, Φ x ∈ space f := by
    rintro ⟨i, w⟩ hx
    refine ⟨⟨σ i, w, ?_, hΦ' i w⟩, ?_⟩
    · rw [h.slot i i.2]
      rfl
    · rintro ⟨j, X, hX, a, ha, e⟩
      obtain ⟨k, rfl, rfl⟩ := hlive j X hX
      refine hx ⟨k, a, by rwa [h.ideal k k.2] at ha, ?_⟩
      rw [← hΨΦ (Quot.mk _ (i, w)), e, hΨ']
  have h2 : ∀ x ∈ space f, Ψ x ∈ (idealSet A)ᶜ := by
    rintro x hx ⟨i, a, ha, e⟩
    refine hx.2 ⟨σ i, _, h.slot i i.2, a, by rwa [h.ideal i i.2], ?_⟩
    rw [← hΦΨ x hx, e, hΦ']
  exact ⟨{
    toFun := fun x => ⟨Φ x, h1 x x.2⟩
    invFun := fun x => ⟨Ψ x, h2 x x.2⟩
    left_inv := fun x => Subtype.ext (hΨΦ x)
    right_inv := fun x => Subtype.ext (hΦΨ x x.2)
    continuous_toFun := (hΦ.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (hΨ.comp continuous_subtype_val).subtype_mk _ }⟩

end IsTable

end FurtherProofs.HaydenSundberg.NamedTetra

end
