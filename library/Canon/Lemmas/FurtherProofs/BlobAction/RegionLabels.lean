/-
Labelled configurations inside a region.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.BlobRegions
import Canon.Lemmas.FurtherProofs.BlobAction.OutermostTuples
import Canon.StatementNotions.PLBlobComplex

/-!
# Labelled configurations inside a region

A ball of a region can be added to every labelled configuration inside the region.  If no blob of
the configuration lies in the ball, then the label of the ball is the difference between the field
on the ball and a fixed representative of its class modulo local relations.  This contracts the
degenerate configurations: those with two blobs in one ball of the region, or with a ball of the
region that is labelled by the difference of two fields.

## Main definitions

* `FurtherProofs.BlobAction.labelsIn`: the labels of the configurations inside a region.
* `FurtherProofs.BlobAction.degenerateLabels`: those that are degenerate at a ball of the region.
* `FurtherProofs.BlobAction.addBall`: adding a ball.

## Main results

* `FurtherProofs.BlobAction.isCollapse`: adding balls contracts the degenerate configurations.
-/

open CategoryTheory Opposite Function PLBlob PLBlob.SystemOfFields PLBlob.LocalRelations
open scoped Classical

universe w

noncomputable section

namespace FurtherProofs.BlobAction

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  {U : LocalRelations S K} {C : Set (S.Field X.boundary)}

section Representatives

variable (U) in
/-- Two fields on a ball with the same boundary value are equivalent if their difference is a local
relation. -/
def fieldSetoid (D : Blob X) : Setoid (S.Field D.ball) where
  r e e' := S.bd e = S.bd e' ∧
    Finsupp.single e 1 - Finsupp.single e' 1 ∈ U.rel D.ball D.isBall_ball (S.bd e)
  iseqv :=
    { refl e := ⟨rfl, by rw [sub_self]; exact zero_mem _⟩
      symm := fun {e e'} h => ⟨h.1.symm, by rw [← neg_sub, ← h.1]; exact neg_mem h.2⟩
      trans := fun {e e' e''} h h' => ⟨h.1.trans h'.1, by
        rw [← sub_add_sub_cancel]
        exact add_mem h.2 (h.1 ▸ h'.2)⟩ }

variable (U) in
/-- A representative of the class of a field on a ball. -/
def representative (D : Blob X) (e : S.Field D.ball) : S.Field D.ball :=
  (Quotient.mk (fieldSetoid U D) e).out

theorem representative_rel (D : Blob X) (e : S.Field D.ball) :
    fieldSetoid U D e (representative U D e) :=
  (fieldSetoid U D).symm (Quotient.mk_out (s := fieldSetoid U D) e)

theorem representative_eq {D : Blob X} {e e' : S.Field D.ball} (h : fieldSetoid U D e e') :
    representative U D e = representative U D e' :=
  congrArg Quotient.out (Quotient.sound (s := fieldSetoid U D) h)

variable (U) in
/-- The restriction of a field to a ball minus its representative. -/
def difference (D : Blob X) (x : S.Field X) : S.Field D.ball →₀ K :=
  Finsupp.single (S.restrict D x) 1 - Finsupp.single (representative U D (S.restrict D x)) 1

theorem difference_mem (D : Blob X) (x : S.Field X) : difference U D x ∈ U.relOn D x :=
  (representative_rel D _).2

end Representatives

variable {P Q : Finset (Blob X)} {a b D : Blob X} {x : S.Field X}
  {v v' : ∀ b : Blob X, S.Field b.ball →₀ K}

section AddBall

theorem minimal_insert (hD : ∀ b ∈ Q, ¬D ≤ b) {t : Blob X} (ht : Minimal (· ∈ Q) t) :
    Minimal (· ∈ insert D Q) t :=
  ⟨Finset.mem_insert_of_mem ht.1, fun _ hb hbt => (Finset.mem_insert.1 hb).elim
    (fun h => absurd (h ▸ hbt) (hD t ht.1)) fun h => ht.2 h hbt⟩

theorem minimal_of_insert {t : Blob X} (ht : Minimal (· ∈ insert D Q) t) (h : t ≠ D) :
    Minimal (· ∈ Q) t :=
  ⟨(Finset.mem_insert.1 ht.1).resolve_left h, fun _ hb => ht.2 (Finset.mem_insert_of_mem hb)⟩

theorem isDiagram_insert (h : U.IsDiagram C Q x v) (hx : S.IsCut (insert D Q) x) :
    U.IsDiagram C (insert D Q) x (update v D (difference U D x)) := by
  refine ⟨⟨hx, h.1.2⟩, fun t ht => ?_⟩
  rcases eq_or_ne t D with rfl | htD
  · rw [update_self]
    exact difference_mem t x
  · rw [update_of_ne htD]
    exact h.2 t (minimal_of_insert ht htD)

/-- The label of a blob that contains another one does not matter. -/
theorem isDiagram_insert_of_not_minimal (h : U.IsDiagram C Q x v) (hx : S.IsCut (insert D Q) x)
    (hD : ¬Minimal (· ∈ insert D Q) D) : U.IsDiagram C (insert D Q) x v :=
  ⟨⟨hx, h.1.2⟩, fun t ht => h.2 t (minimal_of_insert ht fun e => hD (Eq.subst e ht))⟩

theorem isDiagram_of_insert (hD : ∀ b ∈ Q, ¬D ≤ b) {u}
    (h : U.IsDiagram C (insert D Q) x (update v D u)) : U.IsDiagram C Q x v :=
  ⟨⟨h.1.1.mono (Finset.subset_insert D Q), h.1.2⟩, fun t ht => by
    have := h.2 t (minimal_insert hD ht)
    rwa [update_of_ne fun e => hD t ht.1 e.ge] at this⟩

/-- Adding the ball `D`, labelled by the difference between the field and its representative, is
linear in the labels. -/
theorem isMultilinear_insert (hD : ∀ b ∈ Q, ¬D ≤ b) :
    U.IsMultilinear C Q fun x v => U.diagram C (insert D Q) x (update v D (difference U D x)) := by
  intro x v h
  have hdia := isDiagram_insert (D := D) h
  have hne {t : Blob X} (ht : Minimal (· ∈ Q) t) : t ≠ D := fun e => hD t ht.1 e.ge
  refine ⟨fun v' hv' => diagram_congr fun t ht => ?_, fun t ht => ⟨fun e => ?_, ?_⟩⟩
  · rcases eq_or_ne t D with rfl | htD
    · rw [update_self, update_self]
    · rw [update_of_ne htD, update_of_ne htD, hv' t (minimal_of_insert ht htD)]
  · beta_reduce
    by_cases hx : S.IsCut (insert D Q) x
    · rw [← diagram_replace (hdia hx) (minimal_insert hD ht) e]
      refine diagram_congr fun s hs => ?_
      rcases eq_or_ne s D with rfl | hsD
      · rw [update_self, update_self, difference, difference,
          hx.restrict_replace (minimal_insert hD ht) hs.1 fun h => hne ht (hs.eq_of_le
            (Finset.mem_insert_of_mem ht.1) h)]
      · rw [update_of_ne hsD, update_of_ne hsD]
    · rw [diagram_eq_zero fun h' => hx h'.1.1, diagram_eq_zero fun h' => hx ?_]
      have := h'.1.1.replace (minimal_insert hD ht) (S.restrict t x)
      rwa [h.1.1.replace_replace ht rfl, h.1.1.replace_restrict_self ht] at this
  · by_cases hx : S.IsCut (insert D Q) x
    · obtain ⟨g, hg⟩ := exists_linearMap (hdia hx) (minimal_insert hD ht)
      exact ⟨g, fun u => (hg u).trans (congrArg _ (update_comm (hne ht) _ _ _).symm)⟩
    · exact ⟨0, fun u => (diagram_eq_zero fun h' => hx h'.1.1).symm⟩

variable (U C) in
theorem exists_addBall (hD : ∀ b ∈ Q, ¬D ≤ b) :
    ∃ f : U.Labels C Q →ₗ[K] U.Labels C (insert D Q), ∀ x v, f (U.diagram C Q x v) =
      U.diagram C (insert D Q) x (update v D (difference U D x)) := by
  obtain ⟨f, hf⟩ := (isMultilinear_insert (U := U) (C := C) hD).exists_lift
  refine ⟨f, fun x v => ?_⟩
  by_cases h : U.IsDiagram C Q x v
  · exact hf x v h
  · rw [diagram_eq_zero h, map_zero, diagram_eq_zero fun h' => h (isDiagram_of_insert hD h')]

variable (U C) in
/-- The field `x` with the labels `v` on the configuration `Q`. -/
def config (Q : Finset (Blob X)) (x : S.Field X) (v : ∀ b : Blob X, S.Field b.ball →₀ K) :
    (U.labels C).obj (op Q) :=
  U.diagram C Q x v

variable (U C) in
/-- **Adding the ball** `D` to labelled configurations. -/
def addBall (D : Blob X) (Q : Finset (Blob X)) :
    (U.labels C).obj (op Q) →ₗ[K] (U.labels C).obj (op (insert D Q)) :=
  if hD : ∀ b ∈ Q, ¬D ≤ b then (exists_addBall U C hD).choose else 0

theorem addBall_config (hD : ∀ b ∈ Q, ¬D ≤ b) (x : S.Field X)
    (v : ∀ b : Blob X, S.Field b.ball →₀ K) : addBall U C D Q (config U C Q x v) =
      config U C (insert D Q) x (update v D (difference U D x)) := by
  have h : addBall U C D Q = (exists_addBall U C hD).choose := dif_pos hD
  rw [h]
  exact (exists_addBall U C hD).choose_spec x v

theorem config_eq_zero (h : ¬U.IsDiagram C Q x v) : config U C Q x v = 0 := diagram_eq_zero h

theorem config_congr (h : ∀ t, Minimal (· ∈ Q) t → v t = v' t) :
    config U C Q x v = config U C Q x v' :=
  diagram_congr h

end AddBall

section Forget

variable (h : U.IsDiagram C Q x v) (hP : P ⊆ Q) (hPa : P = Q.erase a) (ha : a ∈ Q)
include hPa ha

theorem mem_iff_of_eq_erase (b : Blob X) : b ∈ Q ↔ b = a ∨ b ∈ P := by
  rw [hPa, Finset.mem_erase]
  grind

theorem isForget_res : IsForget (U := U) (C := C) a (SignedTuples.res (U.labels C) hP) := by
  have haP : a ∉ P := hPa ▸ Finset.notMem_erase a Q
  have h : SignedTuples.res (U.labels C) hP = U.forget C haP (mem_iff_of_eq_erase hPa ha) :=
    congrArg ModuleCat.Hom.hom (FinsetFunctor.functor_map
      (V := fun Q => ModuleCat.of K (U.Labels C Q))
      (δ := fun _ _ _ ha h => ModuleCat.ofHom (U.forget C ha h)) _ haP
      (mem_iff_of_eq_erase hPa ha) _)
  rw [h]
  exact U.isForget_forget C haP _

include h

theorem res_config_glue (h' : Minimal (· ∈ Q) a → ∃ b, Minimal (· ∈ P) b ∧ a < b) :
    SignedTuples.res (U.labels C) hP (config U C Q x v) = config U C P x (gluedLabels a x v) :=
  (isForget_res hP hPa ha).glue h h'

theorem res_config_of_not_minimal (h' : ¬Minimal (· ∈ Q) a) :
    SignedTuples.res (U.labels C) hP (config U C Q x v) = config U C P x v :=
  (isForget_res hP hPa ha).eq h (mem_iff_of_eq_erase hPa ha) h'

theorem res_config_sum (ha' : Minimal (· ∈ Q) a) (h' : ∀ b, Minimal (· ∈ P) b → ¬a < b) :
    SignedTuples.res (U.labels C) hP (config U C Q x v) =
      (v a).sum fun e c => c • config U C P (S.replace a e x) v :=
  (isForget_res hP hPa ha).sum h ha' h'

end Forget

variable (r : Region S X)

variable (U C) in
/-- The labels of the configurations in the region `r`. -/
def labelsIn (Q : Finset (Blob X)) : Submodule K ((U.labels C).obj (op Q)) :=
  Submodule.span K {y | ∃ x v, U.IsDiagram C Q x v ∧ r.IsInside Q x ∧ config U C Q x v = y}

/-- The configuration contains two blobs in the ball `D`, or the ball `D` itself, labelled by the
difference of two fields. -/
def IsDegenerate (D : Blob X) (Q : Finset (Blob X)) (v : ∀ b : Blob X, S.Field b.ball →₀ K) :
    Prop :=
  IsCrowded D Q ∨ D ∈ Q ∧ ∃ e e', v D = Finsupp.single e 1 - Finsupp.single e' 1

variable (U C) in
/-- The labels of the configurations in the region `r` that are degenerate at the ball `D`. -/
def degenerateLabels (D : Blob X) (Q : Finset (Blob X)) : Submodule K ((U.labels C).obj (op Q)) :=
  Submodule.span K {y | ∃ x v, U.IsDiagram C Q x v ∧ r.IsInside Q x ∧ IsDegenerate D Q v ∧
    config U C Q x v = y}

variable {r}

theorem config_mem_labelsIn (h : r.IsInside Q x) (v) :
    config U C Q x v ∈ labelsIn U C r Q := by
  by_cases hx : U.IsDiagram C Q x v
  · exact Submodule.subset_span ⟨x, v, hx, h, rfl⟩
  · rw [config_eq_zero hx]
    exact zero_mem _

theorem config_mem_degenerateLabels (h : r.IsInside Q x) (hv : IsDegenerate D Q v) :
    config U C Q x v ∈ degenerateLabels U C r D Q := by
  by_cases hx : U.IsDiagram C Q x v
  · exact Submodule.subset_span ⟨x, v, hx, h, hv, rfl⟩
  · rw [config_eq_zero hx]
    exact zero_mem _

/-- Forgetting a blob of a configuration inside a region gives combinations of configurations inside
the region with the same labels on the blobs that do not contain it. -/
theorem res_config_mem (hP : P ⊆ Q) (hPa : P = Q.erase a) (ha : a ∈ Q)
    {N : Submodule K ((U.labels C).obj (op P))} (h : r.IsInside Q x) (hx : U.IsDiagram C Q x v)
    (hN : ∀ x' v', r.IsInside P x' → (∀ d, ¬a ≤ d → v' d = v d) → config U C P x' v' ∈ N) :
    SignedTuples.res (U.labels C) hP (config U C Q x v) ∈ N := by
  by_cases h' : Minimal (· ∈ Q) a ∧ ∀ b, Minimal (· ∈ P) b → ¬a < b
  · rw [res_config_sum hx hP hPa ha h'.1 h'.2]
    exact sum_mem fun e _ => Submodule.smul_mem _ _
      (hN _ v ((h.replace h'.1 e).mono hP) fun _ _ => rfl)
  · rw [res_config_glue hx hP hPa ha fun ha' => by simpa [ha'] using h']
    exact hN _ _ (h.mono hP) fun d hd => if_neg fun had => hd had.le

/-- Adding a ball commutes with forgetting a blob, unless this blob is the only one in the ball. -/
theorem addBall_res (hP : P ⊆ Q) (hPa : P = Q.erase a) (ha : a ∈ Q) (hD : D ∈ r.blobs) (hDQ : D ∉ Q)
    (h : r.IsInside Q x) (haD : ¬a ≤ D ∨ ∃ b ∈ P, b ≤ D) :
    addBall U C D P (SignedTuples.res (U.labels C) hP (config U C Q x v)) =
      SignedTuples.res (U.labels C) (Finset.insert_subset_insert D hP)
        (addBall U C D Q (config U C Q x v)) := by
  have hDle := h.not_le hD hDQ
  have hDle' (b) (hb : b ∈ P) := hDle b (hP hb)
  by_cases hx : U.IsDiagram C Q x v
  swap
  · rw [config_eq_zero hx]
    simp only [map_zero]
  have hcut := h.isCut_insert hD
  have hx' := isDiagram_insert hx hcut
  have haDne : a ≠ D := ne_of_mem_of_not_mem ha hDQ
  have hPa' : insert D P = (insert D Q).erase a := by
    rw [hPa, Finset.erase_insert_of_ne haDne.symm]
  have ha₁ : a ∈ insert D Q := Finset.mem_insert_of_mem ha
  -- if `D` becomes a twig, then `a` does not lie in `D`
  have haD' (h' : Minimal (· ∈ insert D P) D) : ¬a ≤ D := fun had => by
    obtain ⟨d, hd, hdD⟩ := haD.resolve_left (not_not.2 had)
    exact hDle' d hd (h'.2 (Finset.mem_insert_of_mem hd) hdD)
  rw [addBall_config hDle]
  by_cases h' : Minimal (· ∈ Q) a ∧ ∀ b, Minimal (· ∈ P) b → ¬a < b
  · have hb (b) (hb : Minimal (· ∈ insert D P) b) : ¬a < b := by
      rcases eq_or_ne b D with rfl | hbD
      exacts [fun had => haD' hb had.le, h'.2 b (minimal_of_insert hb hbD)]
    rw [res_config_sum hx hP hPa ha h'.1 h'.2,
      res_config_sum hx' _ hPa' ha₁ (minimal_insert hDle h'.1) hb, update_of_ne haDne]
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun e _ => ?_)
    refine (map_smul _ _ _).trans (congrArg _ ((addBall_config hDle' _ _).trans ?_))
    refine config_congr fun t ht => ?_
    rcases eq_or_ne t D with rfl | htD
    · rw [update_self, update_self, difference, difference, hcut.restrict_replace
        (minimal_insert hDle h'.1) (Finset.mem_insert_self _ _) (haD' ht)]
    · rw [update_of_ne htD, update_of_ne htD]
  · have h₁ (ha' : Minimal (· ∈ Q) a) : ∃ b, Minimal (· ∈ P) b ∧ a < b := by simpa [ha'] using h'
    rw [res_config_glue hx hP hPa ha h₁, res_config_glue hx' _ hPa' ha₁ fun ha' =>
      (h₁ (minimal_of_insert ha' haDne)).imp fun b hb => ⟨minimal_insert hDle' hb.1, hb.2⟩,
      addBall_config hDle']
    refine config_congr fun t ht => ?_
    rcases eq_or_ne t D with rfl | htD
    · rw [update_self, gluedLabels, if_neg fun had => haD' ht had.le, update_self]
    · rw [update_of_ne htD, gluedLabels, gluedLabels, update_of_ne haDne, update_of_ne htD]

theorem labelsIn_induction {N : Submodule K ((U.labels C).obj (op Q))}
    (h : ∀ x v, r.IsInside Q x → U.IsDiagram C Q x v → config U C Q x v ∈ N) :
    labelsIn U C r Q ≤ N :=
  Submodule.span_le.2 fun _ ⟨x, v, hx, hr, e⟩ => e ▸ h x v hr hx

theorem degenerateLabels_induction {N : Submodule K ((U.labels C).obj (op Q))}
    (h : ∀ x v, r.IsInside Q x → U.IsDiagram C Q x v → IsDegenerate D Q v →
      config U C Q x v ∈ N) : degenerateLabels U C r D Q ≤ N :=
  Submodule.span_le.2 fun _ ⟨x, v, hx, hr, hv, e⟩ => e ▸ h x v hr hx hv

/-- Forgetting blobs preserves the labels in a region. -/
theorem res_mem_labelsIn (hP : P ⊆ Q) {y : (U.labels C).obj (op Q)}
    (hy : y ∈ labelsIn U C r Q) :
    SignedTuples.res (U.labels C) hP y ∈ labelsIn U C r P := by
  induction hl : (Q \ P).card using Nat.strong_induction_on generalizing Q with
  | _ l ih =>
  subst hl
  by_cases h : Q ⊆ P
  · obtain rfl := hP.antisymm h
    rwa [SignedTuples.res_refl]
  obtain ⟨a, ha, haP⟩ := Finset.not_subset.1 h
  have hP' : P ⊆ Q.erase a := fun b hb => Finset.mem_erase.2 ⟨fun e => haP (e ▸ hb), hP hb⟩
  have h1 : SignedTuples.res (U.labels C) (Finset.erase_subset a Q) y ∈
      labelsIn U C r (Q.erase a) :=
    labelsIn_induction (N := (labelsIn U C r (Q.erase a)).comap
      (SignedTuples.res (U.labels C) (Finset.erase_subset a Q))) (fun x v h hx =>
        res_config_mem _ rfl ha h hx fun x' v' h' _ => config_mem_labelsIn h' v') hy
  rw [← SignedTuples.res_res _ (Finset.erase_subset a Q) hP']
  refine ih _ (Finset.card_lt_card ?_) hP' h1 rfl
  rw [Finset.erase_sdiff_comm]
  exact Finset.erase_ssubset (Finset.mem_sdiff.2 ⟨ha, haP⟩)

/-- Forgetting a blob outside the ball `D` preserves the degenerate labels at `D`. -/
theorem res_mem_degenerateLabels (hP : P ⊆ Q) (hPa : P = Q.erase a) (ha : a ∈ Q) (haD : ¬a ≤ D)
    {y : (U.labels C).obj (op Q)} (hy : y ∈ degenerateLabels U C r D Q) :
    SignedTuples.res (U.labels C) hP y ∈ degenerateLabels U C r D P := by
  refine degenerateLabels_induction (N := (degenerateLabels U C r D P).comap
    (SignedTuples.res (U.labels C) hP)) (fun x v h hx hv => res_config_mem hP hPa ha h hx
      fun x' v' h' hv' => config_mem_degenerateLabels h' (hv.imp ?_ ?_)) hy
  · rintro ⟨b, hb, b', hb', hbb', hbD, hbD'⟩
    exact ⟨b, hPa ▸ Finset.mem_erase.2 ⟨fun e => haD (e ▸ hbD), hb⟩, b',
      hPa ▸ Finset.mem_erase.2 ⟨fun e => haD (e ▸ hbD'), hb'⟩, hbb', hbD, hbD'⟩
  · rintro ⟨hD, e, e', he⟩
    exact ⟨hPa ▸ Finset.mem_erase.2 ⟨fun e => haD e.ge, hD⟩, e, e', (hv' D haD).trans he⟩

theorem exists_erase_eq {P Q : Finset (Blob X)} (h : P ⊆ Q) (hc : Q.card = P.card + 1) :
    ∃ a ∈ Q, P = Q.erase a := by
  obtain ⟨a, ha, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨h, hc.symm⟩
  exact ⟨a, Finset.mem_insert_self a P, (Finset.erase_insert ha).symm⟩

/-- Forgetting a ball labelled by the difference of two fields and adding it again. -/
theorem addBall_res_config (hx : U.IsDiagram C (insert D Q) x v) (hDQ : D ∉ Q)
    (hDQ' : ∀ b ∈ Q, ¬D ≤ b) (hD : Minimal (· ∈ insert D Q) D)
    (hv : IsDegenerate D (insert D Q) v) :
    addBall U C D Q (SignedTuples.res (U.labels C) (Finset.subset_insert D Q)
      (config U C (insert D Q) x v)) = config U C (insert D Q) x v := by
  have heq {b : Blob X} (hb : b ∈ insert D Q) (hbD : b ≤ D) : b = D := hbD.antisymm (hD.2 hb hbD)
  obtain ⟨-, e, e', he⟩ := hv.resolve_left fun ⟨b, hb, b', hb', hbb', hbD, hbD'⟩ =>
    hbb' ((heq hb hbD).trans (heq hb' hbD').symm)
  obtain ⟨g, hg⟩ := exists_linearMap hx hD
  have hg' (u : U.relOn D x) : config U C (insert D Q) x (update v D u.1) = g u := (hg u).symm
  rw [res_config_sum hx _ (Finset.erase_insert hDQ).symm (Finset.mem_insert_self D Q) hD
    fun b hb h => hDQ' b hb.1 h.le]
  by_cases h0 : v D = 0
  · have h1 : config U C (insert D Q) x v = 0 := by
      rw [← update_eq_self D v, h0]
      exact (hg' 0).trans (map_zero g)
    rw [h0, Finsupp.sum_zero_index, map_zero, h1]
  have hne : e ≠ e' := fun h => h0 (by rw [he, h, sub_self])
  have h1 : (1 : K) ≠ 0 := fun h => h0 (by rw [he, h, Finsupp.single_zero, Finsupp.single_zero,
    sub_zero])
  have hmem := hx.2 D hD
  have hbd {f : S.Field D.ball} (hf : f = e ∨ f = e') : S.bd (S.restrict D x) = S.bd f := by
    refine (U.bd_eq_of_mem hmem f (Finsupp.mem_support_iff.2 ?_)).symm
    rcases hf with rfl | rfl <;> simp [he, hne, hne.symm, h1]
  have hadd {f : S.Field D.ball} (hf : f = e ∨ f = e') :
      ∃ hw : Finsupp.single f 1 - Finsupp.single (representative U D f) 1 ∈ U.relOn D x,
        addBall U C D Q (config U C Q (S.replace D f x) v) = g ⟨_, hw⟩ := by
    have hw : Finsupp.single f 1 - Finsupp.single (representative U D f) 1 ∈ U.relOn D x := by
      have := (representative_rel (U := U) D f).2
      rwa [← hbd hf] at this
    refine ⟨hw, ?_⟩
    rw [addBall_config hDQ', difference, hx.1.1.restrict_replace_self hD (hbd hf), ← hg']
    exact diagram_replace (hx.update hw) hD f
  obtain ⟨hw, h2⟩ := hadd (.inl rfl)
  obtain ⟨hw', h3⟩ := hadd (.inr rfl)
  have hrep : representative U D e = representative U D e' :=
    representative_eq ⟨(hbd (.inl rfl)).symm.trans (hbd (.inr rfl)), by
      rw [← he, ← hbd (.inl rfl)]
      exact hmem⟩
  have hs (f : S.Field D.ball) : ((Finsupp.single f (1 : K)).sum fun e c =>
      c • config U C Q (S.replace D e x) v) = config U C Q (S.replace D f x) v := by
    rw [Finsupp.sum_single_index (by rw [zero_smul]), one_smul]
  have hw₀ : (⟨_, hw⟩ - ⟨_, hw'⟩ : U.relOn D x) = ⟨v D, hmem⟩ := Subtype.ext <|
    (congrArg (Finsupp.single e 1 - Finsupp.single · 1 - _) hrep).trans
      ((sub_sub_sub_cancel_right _ _ _).trans he.symm)
  rw [he, Finsupp.sum_sub_index (fun f c c' => sub_smul c c' _), hs, hs, map_sub, h2, h3]
  refine (map_sub g _ _).symm.trans ?_
  rw [hw₀, ← hg', update_eq_self]

/-- **Adding balls of a region** contracts the degenerate diagrams in the region. -/
theorem isCollapse (r : Region S X) :
    IsCollapse r.blobs (labelsIn U C r) (degenerateLabels U C r) (addBall U C) where
  degenerate_le _ := degenerateLabels_induction fun x v h _ _ => config_mem_labelsIn h v
  res_mem hP y hy := res_mem_labelsIn hP hy
  mem_degenerate {D Q} hD hDQ y hy := by
    refine labelsIn_induction (N := (degenerateLabels U C r D (insert D Q)).comap
      (addBall U C D Q)) (fun x v h _ => ?_) hy
    refine Submodule.mem_comap.2 ?_
    rw [addBall_config (h.not_le hD hDQ)]
    exact config_mem_degenerateLabels (h.insert_ball hD)
      (.inr ⟨Finset.mem_insert_self D Q, _, _, update_self D _ v⟩)
  res_add {D Q} hD hDQ y hy := by
    refine degenerateLabels_induction (N := LinearMap.eqLocus (SignedTuples.res (U.labels C)
      (Finset.subset_insert D Q) ∘ₗ addBall U C D Q) LinearMap.id) (fun x v h hx hv => ?_) hy
    obtain ⟨b, hb, b', hb', hbb', hbD, hbD'⟩ := hv.resolve_right fun h => hDQ h.1
    have hDmin : ¬Minimal (· ∈ insert D Q) D := fun h' =>
      h.not_le hD hDQ b hb (h'.2 (Finset.mem_insert_of_mem hb) hbD)
    rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, addBall_config (h.not_le hD hDQ),
      res_config_of_not_minimal (isDiagram_insert hx (h.isCut_insert hD)) _
        (Finset.erase_insert hDQ).symm (Finset.mem_insert_self D Q) hDmin]
    exact config_congr fun t ht => update_of_ne (ne_of_mem_of_not_mem ht.1 hDQ) _ _
  add_res {D Q} hD hDQ y hy := by
    refine degenerateLabels_induction (N := LinearMap.eqLocus (addBall U C D Q ∘ₗ
      SignedTuples.res (U.labels C) (Finset.subset_insert D Q)) LinearMap.id)
      (fun x v h hx hv => ?_) hy
    have h' := h.mono (Finset.subset_insert D Q)
    have hDQ' := h'.not_le hD hDQ
    rw [LinearMap.mem_eqLocus, LinearMap.comp_apply]
    by_cases hDmin : Minimal (· ∈ insert D Q) D
    · exact addBall_res_config hx hDQ hDQ' hDmin hv
    · rw [res_config_of_not_minimal hx _ (Finset.erase_insert hDQ).symm
        (Finset.mem_insert_self D Q) hDmin, addBall_config hDQ']
      exact config_congr fun t ht => update_of_ne (fun e => hDmin (Eq.subst e ht)) _ _
  add_forget {D Q P} hP hD hDQ hc y hy := by
    obtain ⟨a, ha, hPa⟩ := exists_erase_eq hP hc
    refine degenerateLabels_induction (N := LinearMap.eqLocus
      (addBall U C D P ∘ₗ SignedTuples.res (U.labels C) hP)
      (SignedTuples.res (U.labels C) (Finset.insert_subset_insert D hP) ∘ₗ addBall U C D Q))
      (fun x v h hx hv => addBall_res hP hPa ha hD hDQ h ?_) hy
    obtain ⟨b, hb, b', hb', hbb', hbD, hbD'⟩ := hv.resolve_right fun h => hDQ h.1
    refine .inr ?_
    rcases eq_or_ne b a with rfl | hba
    exacts [⟨b', hPa ▸ Finset.mem_erase.2 ⟨hbb'.symm, hb'⟩, hbD'⟩,
      ⟨b, hPa ▸ Finset.mem_erase.2 ⟨hba, hb⟩, hbD⟩]
  mem_of_ne {D D' Q} hD hD' hne hDQ y hy := by
    refine degenerateLabels_induction (N := (degenerateLabels U C r D (insert D' Q)).comap
      (addBall U C D' Q)) (fun x v h _ hv => ?_) hy
    refine Submodule.mem_comap.2 ?_
    rw [addBall_config (h.not_le hD' hDQ)]
    refine config_mem_degenerateLabels (h.insert_ball hD') (hv.imp ?_ ?_)
    · rintro ⟨b, hb, b', hb', h⟩
      exact ⟨b, Finset.mem_insert_of_mem hb, b', Finset.mem_insert_of_mem hb', h⟩
    · rintro ⟨hD, e, e', he⟩
      exact ⟨Finset.mem_insert_of_mem hD, e, e', (update_of_ne hne _ v).trans he⟩
  res_mem_of_ne {D D' Q} hD hD' hne hDQ y hy :=
    res_mem_degenerateLabels (Finset.subset_insert D' Q) (Finset.erase_insert hDQ).symm
      (Finset.mem_insert_self D' Q) (fun h => hne (r.isAntichain.eq hD' hD h).symm) hy
  forget_or {D D' Q P} hP hD hD' hne hDQ hc := by
    obtain ⟨a, ha, hPa⟩ := exists_erase_eq hP hc
    by_cases haD : a ≤ D
    · refine .inr fun y hy => ?_
      refine degenerateLabels_induction (N := LinearMap.eqLocus
        (addBall U C D' P ∘ₗ SignedTuples.res (U.labels C) hP)
        (SignedTuples.res (U.labels C) (Finset.insert_subset_insert D' hP) ∘ₗ
          addBall U C D' Q))
        (fun x v h hx hv => addBall_res hP hPa ha hD' hDQ h (.inl fun haD' => hne ?_)) hy
      rcases h.2.1.le_or_le (Finset.mem_union_right _ hD) (Finset.mem_union_right _ hD') haD haD'
        with h' | h'
      exacts [r.isAntichain.eq hD hD' h', (r.isAntichain.eq hD' hD h').symm]
    · have haD' : a ≠ D' := fun e => hDQ (e ▸ ha)
      refine .inl ⟨fun y hy => res_mem_degenerateLabels hP hPa ha haD hy, fun y hy =>
        res_mem_degenerateLabels _ ?_ (Finset.mem_insert_of_mem ha) haD hy⟩
      rw [hPa, Finset.erase_insert_of_ne haD'.symm]

end FurtherProofs.BlobAction
