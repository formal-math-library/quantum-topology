/-
Data of the scan of the diagram with 38 crossings, part 15.
-/
import Canon.Lemmas.Khovanov.ColourScan.Decode
import Canon.Lemmas.Knot.KnightMoveScan.Data14

/-!
# Data of the scan of the counterexample, part 15

Stages and steps of the scan of `Knot.knightMoveDiagram`, written as numbers: data of the
steps 27 to 27 and of the stages after them.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan KhovanovB.ColourCycle

set_option maxRecDepth 20000

/-- The step that scans crossing 27. -/
noncomputable def step27 : Step where
  points := [46, 54, 55]
  cuts r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x6dbb66cd9706])) (.tip ([0xd1b9b6cd9706]))) (.fork (.tip
    ([0x6db9b6cd9706])) (.tip ([0xd1baa6cd9706])))) (.fork (.fork (.tip ([0xa9baa6cd9706])) (.tip
    ([0xa9baa6cd9706]))) (.tip ([0xd1bb66cd9706])))) (.fork (.fork (.fork (.tip ([0x75b9d6cd9706]))
    (.tip ([0xd1b9b6cd9706]))) (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1b9d6cd9706])))) (.fork
    (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0xa9bb66cd9706]))) (.tip ([0x6db9b6cd9706]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb46cd9706]))) (.fork (.tip
    ([0xa9baa6cd9706])) (.tip ([0xd1bb46cd9706])))) (.fork (.fork (.tip ([0xd1bb66cd9706])) (.tip
    ([0xd1bb66cd9706]))) (.tip ([0x6db9b6cd9706])))) (.fork (.fork (.fork (.tip ([0xd1baa6cd9706]))
    (.tip ([0x6db9b6cd9706]))) (.tip ([0x6dbb66cd9706]))) (.fork (.fork (.tip ([0xd1b9b6cd9706]))
    (.tip ([0xd1b9d6cd9706]))) (.tip ([0x6dbb66cd9706])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1b9b6cd9706]))) (.fork (.tip ([0xd1bb66cd9706])) (.tip
    ([0xa9bb66cd9706])))) (.fork (.fork (.tip ([0xd1baa6cd9706])) (.tip ([0xa9b9d6cd9706]))) (.tip
    ([0x6dbb66cd9706])))) (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1baa6cd9706])))
    (.tip ([0x6db9b6cd9706]))) (.fork (.fork (.tip ([0x75bb66cd9706])) (.tip ([0xa9baa6cd9706])))
    (.tip ([0xa9b9b6cd9706]))))) (.fork (.fork (.fork (.fork (.tip ([0xa9b9b6cd9706])) (.tip
    ([0xd1b9d6cd9706]))) (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xa9baa6cd9706])))) (.fork (.fork
    (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb46cd9706]))) (.tip ([0xa9bb66cd9706])))) (.fork (.fork
    (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip ([0xd1bb46cd9706]))) (.fork
    (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0x75b9d6cd9706]))) (.tip ([0xa9b9d6cd9706])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706])))
    (.fork (.tip ([0x75b9d6cd9706])) (.tip ([0xd1bb66cd9706])))) (.fork (.fork (.tip
    ([0x6db9b6cd9706])) (.tip ([0x6dbb66cd9706]))) (.tip ([0xa9baa6cd9706])))) (.fork (.fork (.fork
    (.tip ([0x75b9d6cd9706])) (.tip ([0xd1bb46cd9706]))) (.fork (.tip ([0xd1b9b6cd9706])) (.tip
    ([0xd1b9d6cd9706])))) (.fork (.fork (.tip ([0xa9b9b6cd9706])) (.tip ([0xd1bb46cd9706]))) (.tip
    ([0x75bb66cd9706]))))) (.fork (.fork (.fork (.fork (.tip ([0x75b9b6cd9706])) (.tip
    ([0x75b9d6cd9706]))) (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb46cd9706])))) (.fork (.fork
    (.tip ([0x6db9b6cd9706])) (.tip ([0xa9b9b6cd9706]))) (.tip ([0x6db9b6cd9706])))) (.fork (.fork
    (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xa9b9b6cd9706]))) (.tip ([0xd1b9b6cd9706]))) (.fork
    (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1b9d6cd9706]))) (.tip ([0xd1b9b6cd9706])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0x75bb66cd9706]))) (.fork (.tip
    ([0xd1bb46cd9706])) (.tip ([0xd1bb66cd9706])))) (.fork (.fork (.tip ([0xa9b9b6cd9706])) (.tip
    ([0x75bb66cd9706]))) (.tip ([0x6db9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x6dbb66cd9706]))
    (.tip ([0xd1bb46cd9706]))) (.tip ([0x6db9b6cd9706]))) (.fork (.fork (.tip ([0x6db9b6cd9706]))
    (.tip ([0x75b9d6cd9706]))) (.tip ([0x6dbb66cd9706]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xd1b9b6cd9706])) (.tip ([0xd1bb46cd9706]))) (.fork (.tip ([0x75b9d6cd9706])) (.tip
    ([0xa9b9d6cd9706])))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1b9d6cd9706]))) (.tip
    ([0x6dbb66cd9706])))) (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb46cd9706])))
    (.tip ([0xd1b9b6cd9706]))) (.fork (.fork (.tip ([0xd1bb46cd9706])) (.tip ([0x75bb66cd9706])))
    (.tip ([0x6db9b6cd9706])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6dbb66cd9706])) (.tip ([0xd1bb46cd9706]))) (.fork (.tip ([0x6dbb66cd9706])) (.tip
    ([0xd1bb66cd9706])))) (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip
    ([0x6db9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x75b9b6cd9706])) (.tip ([0x6dbb66cd9706])))
    (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1b9d6cd9706])))) (.fork (.fork (.tip
    ([0xd1b9b6cd9706])) (.tip ([0xd1b9d6cd9706]))) (.tip ([0xa9b9b6cd9706]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xa9b9d6cd9706]))) (.fork (.tip ([0x6dbb66cd9706]))
    (.tip ([0xd1bb66cd9706])))) (.fork (.fork (.tip ([0x6dbb66cd9706])) (.tip ([0xd1b9b6cd9706])))
    (.tip ([0x6dbb66cd9706])))) (.fork (.fork (.fork (.tip ([0xd1bb66cd9706])) (.tip
    ([0xd1b9b6cd9706]))) (.tip ([0xa9b9b6cd9706]))) (.fork (.fork (.tip ([0xd1bb66cd9706])) (.tip
    ([0xd1b9d6cd9706]))) (.tip ([0xa9b9b6cd9706])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x75b9b6cd9706])) (.tip ([0xa9b9b6cd9706]))) (.fork (.tip ([0xd1bb66cd9706])) (.tip
    ([0xa9baa6cd9706])))) (.fork (.fork (.tip ([0xa9baa6cd9706])) (.tip ([0x75bb66cd9706]))) (.tip
    ([0xd1b9b6cd9706])))) (.fork (.fork (.fork (.tip ([0xd1baa6cd9706])) (.tip ([0xa9baa6cd9706])))
    (.tip ([0x6dbb66cd9706]))) (.fork (.fork (.tip ([0xa9b9b6cd9706])) (.tip ([0xd1baa6cd9706])))
    (.tip ([0x6db9b6cd9706]))))) (.fork (.fork (.fork (.fork (.tip ([0x75b9b6cd9706])) (.tip
    ([0xd1bb46cd9706]))) (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0x75b9d6cd9706])))) (.fork (.fork
    (.tip ([0x6dbb66cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip ([0x6db9b6cd9706])))) (.fork (.fork
    (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1baa6cd9706]))) (.tip ([0xd1bb46cd9706]))) (.fork
    (.fork (.tip ([0x6dbb66cd9706])) (.tip ([0x75b9d6cd9706]))) (.tip ([0xd1bb66cd9706])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0x6db9b6cd9706])))
    (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0xa9b9b6cd9706])))) (.fork (.fork (.tip
    ([0xd1b9b6cd9706])) (.tip ([0xd1b9b6cd9706]))) (.tip ([0x6db9b6cd9706])))) (.fork (.fork (.fork
    (.tip ([0xd1baa6cd9706])) (.tip ([0xd1bb46cd9706]))) (.fork (.tip ([0x6db9b6cd9706])) (.tip
    ([0xd1b9d6cd9706])))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip
    ([0xa9b9d6cd9706]))))) (.fork (.fork (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip
    ([0x75bb66cd9706]))) (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xa9bb66cd9706])))) (.fork (.fork
    (.tip ([0x75bb66cd9706])) (.tip ([0xd1bb46cd9706]))) (.tip ([0xa9b9b6cd9706])))) (.fork (.fork
    (.fork (.tip ([0x75b9b6cd9706])) (.tip ([0xd1b9b6cd9706]))) (.tip ([0xd1b9b6cd9706]))) (.fork
    (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xa9baa6cd9706]))) (.tip ([0x75bb66cd9706])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x75b9b6cd9706])) (.tip ([0xd1bb46cd9706]))) (.fork (.tip
    ([0xd1bb66cd9706])) (.tip ([0xd1baa6cd9706])))) (.fork (.fork (.tip ([0x6dbb66cd9706])) (.tip
    ([0xa9baa6cd9706]))) (.tip ([0xd1b9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x6dbb66cd9706]))
    (.tip ([0xd1bb66cd9706]))) (.tip ([0x6db9b6cd9706]))) (.fork (.fork (.tip ([0xd1bb46cd9706]))
    (.tip ([0x75b9d6cd9706]))) (.tip ([0x6dbb66cd9706]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x6db9b6cd9706])) (.tip ([0x6db9b6cd9706]))) (.fork (.tip ([0x75b9d6cd9706])) (.tip
    ([0x75b9d6cd9706])))) (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip
    ([0xa9b9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x75b9d6cd9706])) (.tip ([0xd1bb46cd9706])))
    (.tip ([0xd1bb46cd9706]))) (.fork (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0xa9bb66cd9706])))
    (.tip ([0xd1b9b6cd9706]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6db9b6cd9706])) (.tip ([0xd1b9b6cd9706]))) (.fork (.tip ([0x6db9b6cd9706])) (.tip
    ([0xa9bb66cd9706])))) (.fork (.fork (.tip ([0xa9baa6cd9706])) (.tip ([0xd1baa6cd9706]))) (.tip
    ([0x6db9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x75b9b6cd9706])) (.tip ([0xd1b9b6cd9706])))
    (.fork (.tip ([0x6dbb66cd9706])) (.tip ([0xd1b9d6cd9706])))) (.fork (.fork (.tip
    ([0x6db9b6cd9706])) (.tip ([0xd1bb46cd9706]))) (.tip ([0xd1b9b6cd9706]))))) (.fork (.fork (.fork
    (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xa9bb66cd9706]))) (.fork (.tip ([0x6dbb66cd9706]))
    (.tip ([0xd1bb66cd9706])))) (.fork (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0xd1bb46cd9706])))
    (.tip ([0x6db9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x75b9d6cd9706])) (.tip
    ([0xd1b9b6cd9706]))) (.tip ([0x75b9d6cd9706]))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip
    ([0x75b9d6cd9706]))) (.tip ([0xa9b9b6cd9706])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x75bb66cd9706])) (.tip ([0xd1b9b6cd9706]))) (.fork (.tip ([0xd1bb66cd9706])) (.tip
    ([0xa9baa6cd9706])))) (.fork (.fork (.tip ([0xa9b9b6cd9706])) (.tip ([0x75bb66cd9706]))) (.tip
    ([0xd1b9b6cd9706])))) (.fork (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xa9baa6cd9706])))
    (.tip ([0x6db9b6cd9706]))) (.fork (.fork (.tip ([0xa9b9b6cd9706])) (.tip ([0xa9baa6cd9706])))
    (.tip ([0x6db9b6cd9706]))))) (.fork (.fork (.fork (.fork (.tip ([0x75b9d6cd9706])) (.tip
    ([0x75bb66cd9706]))) (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1b9d6cd9706])))) (.fork (.fork
    (.tip ([0x75bb66cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip ([0x6db9b6cd9706])))) (.fork (.fork
    (.fork (.tip ([0xa9b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip ([0xd1bb46cd9706]))) (.fork
    (.fork (.tip ([0xa9bb66cd9706])) (.tip ([0x75b9d6cd9706]))) (.tip ([0xd1b9d6cd9706])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0x6db9b6cd9706])))
    (.fork (.tip ([0x75bb66cd9706])) (.tip ([0xd1b9b6cd9706])))) (.fork (.fork (.tip
    ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip ([0xa9bb66cd9706])))) (.fork (.fork (.fork
    (.tip ([0x75b9d6cd9706])) (.tip ([0xd1bb66cd9706]))) (.fork (.tip ([0xd1b9b6cd9706])) (.tip
    ([0xd1b9d6cd9706])))) (.fork (.fork (.tip ([0xa9bb66cd9706])) (.tip ([0xd1bb46cd9706]))) (.tip
    ([0xd1b9d6cd9706]))))) (.fork (.fork (.fork (.fork (.tip ([0xa9b9b6cd9706])) (.tip
    ([0x75bb66cd9706]))) (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xa9bb66cd9706])))) (.fork (.fork
    (.tip ([0x6db9b6cd9706])) (.tip ([0xa9bb66cd9706]))) (.tip ([0x6dbb66cd9706])))) (.fork (.fork
    (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1b9b6cd9706]))) (.tip ([0xd1b9b6cd9706]))) (.fork
    (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xa9baa6cd9706]))) (.tip ([0x75bb66cd9706])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0x75bb66cd9706]))) (.fork (.tip
    ([0xd1bb46cd9706])) (.tip ([0xd1baa6cd9706])))) (.fork (.fork (.tip ([0xa9bb66cd9706])) (.tip
    ([0xa9bb66cd9706]))) (.tip ([0xa9b9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x6dbb66cd9706]))
    (.tip ([0xd1bb46cd9706]))) (.tip ([0x6db9b6cd9706]))) (.fork (.fork (.tip ([0x6db9b6cd9706]))
    (.tip ([0xd1b9d6cd9706]))) (.tip ([0x6dbb66cd9706]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xd1b9b6cd9706])) (.tip ([0xd1bb46cd9706]))) (.fork (.tip ([0x75b9d6cd9706])) (.tip
    ([0xd1b9d6cd9706])))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1b9d6cd9706]))) (.tip
    ([0xd1b9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb46cd9706])))
    (.tip ([0xd1bb46cd9706]))) (.fork (.fork (.tip ([0xd1bb46cd9706])) (.tip ([0xa9baa6cd9706])))
    (.tip ([0x75bb66cd9706])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6dbb66cd9706])) (.tip ([0xd1bb46cd9706]))) (.fork (.tip ([0x75b9d6cd9706])) (.tip
    ([0xd1bb66cd9706])))) (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xa9bb66cd9706]))) (.tip
    ([0x6db9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x75bb66cd9706])) (.tip ([0xd1b9b6cd9706])))
    (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1b9d6cd9706])))) (.fork (.fork (.tip
    ([0xd1b9b6cd9706])) (.tip ([0xd1bb46cd9706]))) (.tip ([0xd1bb66cd9706]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x75b9b6cd9706])) (.tip ([0x75b9d6cd9706]))) (.fork (.tip ([0xd1bb66cd9706]))
    (.tip ([0xd1bb46cd9706])))) (.fork (.fork (.tip ([0x6dbb66cd9706])) (.tip ([0x6db9b6cd9706])))
    (.tip ([0x6db9b6cd9706])))) (.fork (.fork (.fork (.tip ([0xd1bb66cd9706])) (.tip
    ([0xd1b9b6cd9706]))) (.tip ([0xa9b9d6cd9706]))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip
    ([0xa9b9d6cd9706]))) (.tip ([0xd1b9b6cd9706])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd1b9b6cd9706])) (.tip ([0xd1bb46cd9706]))) (.fork (.tip ([0xd1bb66cd9706])) (.tip
    ([0xd1bb46cd9706])))) (.fork (.fork (.tip ([0xa9b9b6cd9706])) (.tip ([0x75bb66cd9706]))) (.tip
    ([0xd1bb66cd9706])))) (.fork (.fork (.fork (.tip ([0x75b9d6cd9706])) (.tip ([0xa9bb66cd9706])))
    (.tip ([0x6db9b6cd9706]))) (.fork (.fork (.tip ([0xa9bb66cd9706])) (.tip ([0xa9bb66cd9706])))
    (.tip ([0xd1b9d6cd9706]))))) (.fork (.fork (.fork (.fork (.tip ([0xd1bb66cd9706])) (.tip
    ([0xd1bb46cd9706]))) (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0x75b9d6cd9706])))) (.fork (.fork
    (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip ([0x6dbb66cd9706])))) (.fork (.fork
    (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip ([0x6db9b6cd9706]))) (.fork
    (.fork (.tip ([0xa9bb66cd9706])) (.tip ([0x75b9d6cd9706]))) (.tip ([0xd1b9b6cd9706])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x75b9d6cd9706])) (.tip ([0xd1b9b6cd9706])))
    (.fork (.tip ([0xd1bb46cd9706])) (.tip ([0xa9b9b6cd9706])))) (.fork (.fork (.tip
    ([0x6dbb66cd9706])) (.tip ([0xa9bb66cd9706]))) (.tip ([0x6db9b6cd9706])))) (.fork (.fork (.fork
    (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip ([0x6db9b6cd9706]))) (.fork (.fork
    (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip ([0xd1b9b6cd9706]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa9b9b6cd9706])) (.tip ([0x75b9d6cd9706]))) (.fork (.tip
    ([0xd1b9b6cd9706])) (.tip ([0xa9baa6cd9706])))) (.fork (.fork (.tip ([0x75b9b6cd9706])) (.tip
    ([0xa9baa6cd9706]))) (.tip ([0xa9b9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x75b9b6cd9706]))
    (.tip ([0xd1bb66cd9706]))) (.tip ([0xd1b9b6cd9706]))) (.fork (.fork (.tip ([0xa9baa6cd9706]))
    (.tip ([0xa9baa6cd9706]))) (.tip ([0xa9b9d6cd9706])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1bb46cd9706]))) (.fork (.tip ([0xa9baa6cd9706])) (.tip
    ([0xd1baa6cd9706])))) (.fork (.fork (.tip ([0xd1bb46cd9706])) (.tip ([0xa9bb66cd9706]))) (.tip
    ([0xd1b9b6cd9706])))) (.fork (.fork (.fork (.tip ([0xa9bb66cd9706])) (.tip ([0xd1bb66cd9706])))
    (.tip ([0x6db9b6cd9706]))) (.fork (.fork (.tip ([0xa9b9b6cd9706])) (.tip ([0xd1b9d6cd9706])))
    (.tip ([0xd1b9b6cd9706]))))) (.fork (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip
    ([0x6dbb66cd9706]))) (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xa9b9d6cd9706])))) (.fork (.fork
    (.tip ([0x6db9b6cd9706])) (.tip ([0xa9bb66cd9706]))) (.tip ([0x6db9b6cd9706])))) (.fork (.fork
    (.fork (.tip ([0xa9baa6cd9706])) (.tip ([0xa9baa6cd9706]))) (.tip ([0xd1bb66cd9706]))) (.fork
    (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1baa6cd9706]))) (.tip ([0x6db9b6cd9706]))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x6dbb66cd9706])) (.tip
    ([0xd1b9b6cd9706]))) (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xa9bb66cd9706])))) (.fork (.fork
    (.tip ([0xd1baa6cd9706])) (.tip ([0xd1baa6cd9706]))) (.tip ([0xd1bb66cd9706])))) (.fork (.fork
    (.fork (.tip ([0xd1b9d6cd9706])) (.tip ([0x6db9b6cd9706]))) (.fork (.tip ([0xd1b9b6cd9706]))
    (.tip ([0x75b9d6cd9706])))) (.fork (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0xd1bb66cd9706])))
    (.tip ([0x6dbb66cd9706]))))) (.fork (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip
    ([0xd1bb46cd9706]))) (.fork (.tip ([0xd1baa6cd9706])) (.tip ([0xd1bb46cd9706])))) (.fork (.fork
    (.tip ([0xd1bb66cd9706])) (.tip ([0xd1bb46cd9706]))) (.tip ([0xd1b9b6cd9706])))) (.fork (.fork
    (.fork (.tip ([0xd1baa6cd9706])) (.tip ([0xd1b9b6cd9706]))) (.tip ([0xd1bb66cd9706]))) (.fork
    (.fork (.tip ([0xa9b9b6cd9706])) (.tip ([0x75b9d6cd9706]))) (.tip ([0xa9b9b6cd9706])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x75bb66cd9706])) (.tip ([0x6db9b6cd9706]))) (.fork (.tip
    ([0xd1bb66cd9706])) (.tip ([0xd1bb66cd9706])))) (.fork (.fork (.tip ([0xa9b9b6cd9706])) (.tip
    ([0xa9b9d6cd9706]))) (.tip ([0x6db9b6cd9706])))) (.fork (.fork (.fork (.tip ([0xd1b9b6cd9706]))
    (.tip ([0xa9baa6cd9706]))) (.tip ([0xd1b9b6cd9706]))) (.fork (.fork (.tip ([0xa9bb66cd9706]))
    (.tip ([0xd1baa6cd9706]))) (.tip ([0xa9b9b6cd9706]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xd1b9b6cd9706])) (.tip ([0x75bb66cd9706]))) (.fork (.tip ([0x6db9b6cd9706])) (.tip
    ([0xd1baa6cd9706])))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip
    ([0xd1bb66cd9706])))) (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706])))
    (.tip ([0xd1bb46cd9706]))) (.fork (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0xd1b9d6cd9706])))
    (.tip ([0xa9b9d6cd9706]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.fork (.tip ([0x75bb66cd9706])) (.tip
    ([0xd1b9b6cd9706])))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip
    ([0xa9baa6cd9706])))) (.fork (.fork (.fork (.tip ([0x75b9d6cd9706])) (.tip ([0xd1bb66cd9706])))
    (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0x75b9d6cd9706])))) (.fork (.fork (.tip
    ([0xa9b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip ([0xd1b9d6cd9706]))))) (.fork (.fork (.fork
    (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1b9d6cd9706]))) (.fork (.tip ([0x6db9b6cd9706]))
    (.tip ([0xd1bb66cd9706])))) (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1b9b6cd9706])))
    (.tip ([0xd1b9b6cd9706])))) (.fork (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip
    ([0x6db9b6cd9706]))) (.tip ([0x6db9b6cd9706]))) (.fork (.fork (.tip ([0xa9bb66cd9706])) (.tip
    ([0xd1baa6cd9706]))) (.tip ([0xd1b9b6cd9706])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.fork (.tip ([0xd1bb46cd9706])) (.tip
    ([0xd1baa6cd9706])))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xa9bb66cd9706]))) (.tip
    ([0xa9b9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706])))
    (.tip ([0xd1b9b6cd9706]))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0x75b9d6cd9706])))
    (.tip ([0x6db9b6cd9706]))))) (.fork (.fork (.fork (.fork (.tip ([0xa9b9b6cd9706])) (.tip
    ([0xd1bb66cd9706]))) (.fork (.tip ([0xd1b9d6cd9706])) (.tip ([0xa9b9d6cd9706])))) (.fork (.fork
    (.tip ([0xd1b9b6cd9706])) (.tip ([0x75b9d6cd9706]))) (.tip ([0xd1b9b6cd9706])))) (.fork (.fork
    (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1bb46cd9706]))) (.tip ([0xd1bb66cd9706]))) (.fork
    (.fork (.tip ([0xa9bb66cd9706])) (.tip ([0xa9baa6cd9706]))) (.tip ([0x6db9b6cd9706]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x6dbb66cd9706])) (.tip
    ([0xd1bb66cd9706]))) (.fork (.tip ([0xd1b9d6cd9706])) (.tip ([0xd1bb66cd9706])))) (.fork (.fork
    (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip ([0x6db9b6cd9706])))) (.fork (.fork
    (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0x6db9b6cd9706]))) (.fork (.tip ([0x6db9b6cd9706]))
    (.tip ([0xa9b9d6cd9706])))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1bb66cd9706])))
    (.tip ([0xa9b9b6cd9706]))))) (.fork (.fork (.fork (.fork (.tip ([0x6dbb66cd9706])) (.tip
    ([0xd1b9d6cd9706]))) (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1bb66cd9706])))) (.fork (.fork
    (.tip ([0x6dbb66cd9706])) (.tip ([0x6db9b6cd9706]))) (.tip ([0xd1bb66cd9706])))) (.fork (.fork
    (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0x6db9b6cd9706]))) (.tip ([0xa9b9b6cd9706]))) (.fork
    (.fork (.tip ([0xa9b9b6cd9706])) (.tip ([0x75b9d6cd9706]))) (.tip ([0x6db9b6cd9706])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1b9b6cd9706]))) (.fork (.tip
    ([0xd1bb66cd9706])) (.tip ([0xd1baa6cd9706])))) (.fork (.fork (.tip ([0xd1baa6cd9706])) (.tip
    ([0xd1bb66cd9706]))) (.tip ([0x6dbb66cd9706])))) (.fork (.fork (.fork (.tip ([0xd1baa6cd9706]))
    (.tip ([0xd1baa6cd9706]))) (.tip ([0x6db9b6cd9706]))) (.fork (.fork (.tip ([0xd1b9b6cd9706]))
    (.tip ([0xa9bb66cd9706]))) (.tip ([0xd1b9b6cd9706]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x75bb66cd9706])) (.tip ([0xd1bb66cd9706]))) (.fork (.tip ([0xd1b9b6cd9706])) (.tip
    ([0xd1b9d6cd9706])))) (.fork (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip
    ([0xd1b9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706])))
    (.tip ([0xd1bb46cd9706]))) (.fork (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0x75b9d6cd9706])))
    (.tip ([0xd1b9b6cd9706]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd1b9b6cd9706])) (.tip ([0x6db9b6cd9706]))) (.fork (.tip ([0xd1bb46cd9706])) (.tip
    ([0xa9b9b6cd9706])))) (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1b9b6cd9706]))) (.tip
    ([0x6db9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706])))
    (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1b9d6cd9706])))) (.fork (.fork (.tip
    ([0xd1b9b6cd9706])) (.tip ([0xd1bb46cd9706]))) (.tip ([0x75b9b6cd9706]))))) (.fork (.fork (.fork
    (.fork (.tip ([0xa9b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.fork (.tip ([0xd1b9b6cd9706]))
    (.tip ([0xd1bb66cd9706])))) (.fork (.fork (.tip ([0x75b9b6cd9706])) (.tip ([0xd1bb66cd9706])))
    (.tip ([0xd1b9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x75b9b6cd9706])) (.tip
    ([0xd1bb46cd9706]))) (.tip ([0x75b9b6cd9706]))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip
    ([0xa9baa6cd9706]))) (.tip ([0x75bb66cd9706])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd1b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.fork (.tip ([0xa9baa6cd9706])) (.tip
    ([0xa9baa6cd9706])))) (.fork (.fork (.tip ([0x6dbb66cd9706])) (.tip ([0xa9bb66cd9706]))) (.tip
    ([0xa9b9b6cd9706])))) (.fork (.fork (.fork (.tip ([0xa9baa6cd9706])) (.tip ([0xd1bb66cd9706])))
    (.tip ([0xd1b9b6cd9706]))) (.fork (.fork (.tip ([0xa9b9b6cd9706])) (.tip ([0x75b9d6cd9706])))
    (.tip ([0x6db9b6cd9706]))))) (.fork (.fork (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip
    ([0x6db9b6cd9706]))) (.fork (.tip ([0xd1b9d6cd9706])) (.tip ([0xa9b9d6cd9706])))) (.fork (.fork
    (.tip ([0xd1b9b6cd9706])) (.tip ([0x75bb66cd9706]))) (.tip ([0x6db9b6cd9706])))) (.fork (.fork
    (.fork (.tip ([0xa9baa6cd9706])) (.tip ([0xa9bb66cd9706]))) (.tip ([0xd1bb66cd9706]))) (.fork
    (.fork (.tip ([0x6dbb66cd9706])) (.tip ([0xa9baa6cd9706]))) (.tip ([0x6db9b6cd9706])))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x6dbb66cd9706])) (.tip
    ([0xd1b9b6cd9706]))) (.fork (.tip ([0x6dbb66cd9706])) (.tip ([0xa9bb66cd9706])))) (.fork (.fork
    (.tip ([0xd1baa6cd9706])) (.tip ([0xd1baa6cd9706]))) (.tip ([0xd1b9b6cd9706])))) (.fork (.fork
    (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0x6dbb66cd9706]))) (.fork (.tip ([0x6db9b6cd9706]))
    (.tip ([0xa9b9d6cd9706])))) (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1b9d6cd9706])))
    (.tip ([0xd1b9b6cd9706]))))) (.fork (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip
    ([0xa9bb66cd9706]))) (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb46cd9706])))) (.fork (.fork
    (.tip ([0xd1bb66cd9706])) (.tip ([0xd1b9b6cd9706]))) (.tip ([0xd1b9b6cd9706])))) (.fork (.fork
    (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0x6db9b6cd9706]))) (.tip ([0xd1b9d6cd9706]))) (.fork
    (.fork (.tip ([0xa9bb66cd9706])) (.tip ([0x75b9d6cd9706]))) (.tip ([0xa9b9b6cd9706])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x75b9b6cd9706])) (.tip ([0x6db9b6cd9706]))) (.fork (.tip
    ([0xd1bb66cd9706])) (.tip ([0xd1baa6cd9706])))) (.fork (.fork (.tip ([0xa9bb66cd9706])) (.tip
    ([0xd1bb66cd9706]))) (.tip ([0x6db9b6cd9706])))) (.fork (.fork (.fork (.tip ([0xa9baa6cd9706]))
    (.tip ([0xd1baa6cd9706]))) (.tip ([0xd1b9b6cd9706]))) (.fork (.fork (.tip ([0xd1b9b6cd9706]))
    (.tip ([0xa9baa6cd9706]))) (.tip ([0xd1b9b6cd9706]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x75b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.fork (.tip ([0x6dbb66cd9706])) (.tip
    ([0xd1b9d6cd9706])))) (.fork (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0xd1bb46cd9706]))) (.tip
    ([0xd1b9b6cd9706])))) (.fork (.fork (.fork (.tip ([0xa9b9b6cd9706])) (.tip ([0xd1baa6cd9706])))
    (.tip ([0xd1bb46cd9706]))) (.fork (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0xd1b9d6cd9706])))
    (.tip ([0xd1bb66cd9706]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6db9b6cd9706])) (.tip ([0xd1b9b6cd9706]))) (.fork (.tip ([0x75bb66cd9706])) (.tip
    ([0xa9b9b6cd9706])))) (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xa9bb66cd9706]))) (.tip
    ([0x6db9b6cd9706])))) (.fork (.fork (.fork (.tip ([0xa9baa6cd9706])) (.tip ([0xd1bb46cd9706])))
    (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1bb46cd9706])))) (.fork (.fork (.tip
    ([0xd1b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip ([0xd1b9d6cd9706]))))) (.fork (.fork (.fork
    (.fork (.tip ([0xa9b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.fork (.tip ([0x6dbb66cd9706]))
    (.tip ([0xd1bb66cd9706])))) (.fork (.fork (.tip ([0x75bb66cd9706])) (.tip ([0xd1bb46cd9706])))
    (.tip ([0xd1bb66cd9706])))) (.fork (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip
    ([0x6db9b6cd9706]))) (.tip ([0x75b9b6cd9706]))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip
    ([0xa9baa6cd9706]))) (.tip ([0x75bb66cd9706])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x75b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.fork (.tip ([0x6dbb66cd9706])) (.tip
    ([0xa9baa6cd9706])))) (.fork (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip
    ([0xa9b9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x6dbb66cd9706])) (.tip ([0xd1bb66cd9706])))
    (.tip ([0xd1b9b6cd9706]))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0x75b9d6cd9706])))
    (.tip ([0x6dbb66cd9706]))))) (.fork (.fork (.fork (.fork (.tip ([0xa9b9d6cd9706])) (.tip
    ([0xd1bb66cd9706]))) (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0x75b9d6cd9706])))) (.fork (.fork
    (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip ([0xa9b9b6cd9706])))) (.fork (.fork
    (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip ([0xd1bb46cd9706]))) (.fork
    (.fork (.tip ([0xd1bb46cd9706])) (.tip ([0xa9bb66cd9706]))) (.tip ([0xd1b9b6cd9706]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x6dbb66cd9706])) (.tip
    ([0xd1bb66cd9706]))) (.fork (.tip ([0x75b9d6cd9706])) (.tip ([0xd1bb66cd9706])))) (.fork (.fork
    (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip ([0x6dbb66cd9706])))) (.fork (.fork
    (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0xd1bb46cd9706]))) (.fork (.tip ([0x6db9b6cd9706]))
    (.tip ([0x75b9d6cd9706])))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1bb46cd9706])))
    (.tip ([0xd1bb66cd9706]))))) (.fork (.fork (.fork (.fork (.tip ([0x75b9b6cd9706])) (.tip
    ([0xd1b9d6cd9706]))) (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706])))) (.fork (.fork
    (.tip ([0x6db9b6cd9706])) (.tip ([0xd1b9b6cd9706]))) (.tip ([0xd1b9b6cd9706])))) (.fork (.fork
    (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0xa9b9b6cd9706]))) (.tip ([0x6db9b6cd9706]))) (.fork
    (.fork (.tip ([0xa9b9b6cd9706])) (.tip ([0xa9b9d6cd9706]))) (.tip ([0xd1b9b6cd9706])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb46cd9706]))) (.fork (.tip
    ([0xd1bb46cd9706])) (.tip ([0xd1bb46cd9706])))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip
    ([0xd1bb66cd9706]))) (.tip ([0x6db9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x6dbb66cd9706]))
    (.tip ([0xa9bb66cd9706]))) (.tip ([0xd1b9b6cd9706]))) (.fork (.fork (.tip ([0xa9baa6cd9706]))
    (.tip ([0xd1baa6cd9706]))) (.tip ([0xa9b9d6cd9706]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xa9b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.fork (.tip ([0xd1b9b6cd9706])) (.tip
    ([0xd1b9d6cd9706])))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0x75b9d6cd9706]))) (.tip
    ([0x6dbb66cd9706])))) (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706])))
    (.tip ([0x6db9b6cd9706]))) (.fork (.fork (.tip ([0xd1bb46cd9706])) (.tip ([0xd1b9d6cd9706])))
    (.tip ([0x6db9b6cd9706]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6db9b6cd9706])) (.tip ([0xd1b9b6cd9706]))) (.fork (.tip ([0xd1bb46cd9706])) (.tip
    ([0xd1b9b6cd9706])))) (.fork (.fork (.tip ([0xa9baa6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip
    ([0x6db9b6cd9706])))) (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xa9baa6cd9706])))
    (.tip ([0xd1b9b6cd9706]))) (.fork (.fork (.tip ([0xd1bb66cd9706])) (.tip ([0xa9baa6cd9706])))
    (.tip ([0xd1b9b6cd9706]))))) (.fork (.fork (.fork (.fork (.tip ([0xa9b9b6cd9706])) (.tip
    ([0x75b9d6cd9706]))) (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xa9baa6cd9706])))) (.fork (.fork
    (.tip ([0x75b9b6cd9706])) (.tip ([0xd1baa6cd9706]))) (.tip ([0xd1b9b6cd9706])))) (.fork (.fork
    (.fork (.tip ([0x75b9b6cd9706])) (.tip ([0xd1b9b6cd9706]))) (.tip ([0xa9baa6cd9706]))) (.fork
    (.fork (.tip ([0xd1baa6cd9706])) (.tip ([0xa9baa6cd9706]))) (.tip ([0xd1b9d6cd9706])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x6db9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.fork (.tip
    ([0xd1baa6cd9706])) (.tip ([0xd1bb46cd9706])))) (.fork (.fork (.tip ([0xd1bb46cd9706])) (.tip
    ([0xd1bb66cd9706]))) (.tip ([0xa9bb66cd9706])))) (.fork (.fork (.fork (.tip ([0xa9bb66cd9706]))
    (.tip ([0xd1bb66cd9706]))) (.tip ([0xd1b9b6cd9706]))) (.fork (.fork (.tip ([0xa9b9b6cd9706]))
    (.tip ([0x75b9d6cd9706]))) (.tip ([0x6db9b6cd9706]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xd1b9b6cd9706])) (.tip ([0x6db9b6cd9706]))) (.fork (.tip ([0x6db9b6cd9706])) (.tip
    ([0x75b9d6cd9706])))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xd1bb66cd9706]))) (.tip
    ([0x6db9b6cd9706])))) (.fork (.fork (.fork (.tip ([0xd1baa6cd9706])) (.tip ([0xd1baa6cd9706])))
    (.tip ([0xd1bb66cd9706]))) (.fork (.fork (.tip ([0xd1b9b6cd9706])) (.tip ([0xa9baa6cd9706])))
    (.tip ([0xd1b9b6cd9706]))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x6dbb76cdd706])) (.tip ([0xd1b9b6cdd706]))) (.fork (.tip
    ([0xddb9b6cdd706])) (.tip ([0xd1baa6cdd706])))) (.fork (.fork (.tip ([0xddbaa6cdd706])) (.tip
    ([0xddbaa6cdd706]))) (.tip ([0xd1bb76cdd706])))) (.fork (.fork (.fork (.tip ([0xddb9d6cdd706]))
    (.tip ([0xd1b9b6cdd706]))) (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1b9d6cdd706])))) (.fork
    (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xa9bb76cdd706]))) (.tip ([0xddb9b6cdd706]))))) (.fork
    (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xddbb46cdd706]))) (.fork (.tip
    ([0xddbaa6cdd706])) (.tip ([0xddbb46cdd706])))) (.fork (.fork (.tip ([0xd1bb76cdd706])) (.tip
    ([0xd1bb76cdd706]))) (.tip ([0xddb9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xd1baa6cdd706]))
    (.tip ([0xddb9b6cdd706]))) (.tip ([0x6dbb76cdd706]))) (.fork (.fork (.tip ([0xd1b9b6cdd706]))
    (.tip ([0xd1b9d6cdd706]))) (.tip ([0x6dbb76cdd706])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1b9b6cdd706]))) (.fork (.tip ([0xd1bb76cdd706])) (.tip
    ([0xa9bb76cdd706])))) (.fork (.fork (.tip ([0xd1baa6cdd706])) (.tip ([0xa9b9d6cdd706]))) (.tip
    ([0x6dbb76cdd706])))) (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1baa6cdd706])))
    (.tip ([0xddb9b6cdd706]))) (.fork (.fork (.tip ([0x75bb76cdd706])) (.tip ([0xddbaa6cdd706])))
    (.tip ([0xa9b9b6cdd706]))))) (.fork (.fork (.fork (.fork (.tip ([0xa9b9b6cdd706])) (.tip
    ([0xd1b9d6cdd706]))) (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xddbaa6cdd706])))) (.fork (.fork
    (.tip ([0xddb9b6cdd706])) (.tip ([0xddbb46cdd706]))) (.tip ([0xa9bb76cdd706])))) (.fork (.fork
    (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip ([0xddbb46cdd706]))) (.fork
    (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xddb9d6cdd706]))) (.tip ([0xa9b9d6cdd706])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706])))
    (.fork (.tip ([0xddb9d6cdd706])) (.tip ([0xd1bb76cdd706])))) (.fork (.fork (.tip
    ([0xddb9b6cdd706])) (.tip ([0x6dbb76cdd706]))) (.tip ([0xddbaa6cdd706])))) (.fork (.fork (.fork
    (.tip ([0xddb9d6cdd706])) (.tip ([0xddbb46cdd706]))) (.fork (.tip ([0xd1b9b6cdd706])) (.tip
    ([0xd1b9d6cdd706])))) (.fork (.fork (.tip ([0xa9b9b6cdd706])) (.tip ([0xddbb46cdd706]))) (.tip
    ([0x75bb76cdd706]))))) (.fork (.fork (.fork (.fork (.tip ([0x75b9b6cdd706])) (.tip
    ([0xddb9d6cdd706]))) (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xddbb46cdd706])))) (.fork (.fork
    (.tip ([0xddb9b6cdd706])) (.tip ([0xa9b9b6cdd706]))) (.tip ([0xddb9b6cdd706])))) (.fork (.fork
    (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xa9b9b6cdd706]))) (.tip ([0xd1b9b6cdd706]))) (.fork
    (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1b9d6cdd706]))) (.tip ([0xd1b9b6cdd706])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0x75bb76cdd706]))) (.fork (.tip
    ([0xddbb46cdd706])) (.tip ([0xd1bb76cdd706])))) (.fork (.fork (.tip ([0xa9b9b6cdd706])) (.tip
    ([0x75bb76cdd706]))) (.tip ([0xddb9b6cdd706])))) (.fork (.fork (.fork (.tip ([0x6dbb76cdd706]))
    (.tip ([0xddbb46cdd706]))) (.tip ([0xddb9b6cdd706]))) (.fork (.fork (.tip ([0xddb9b6cdd706]))
    (.tip ([0xddb9d6cdd706]))) (.tip ([0x6dbb76cdd706]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xd1b9b6cdd706])) (.tip ([0xddbb46cdd706]))) (.fork (.tip ([0xddb9d6cdd706])) (.tip
    ([0xa9b9d6cdd706])))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1b9d6cdd706]))) (.tip
    ([0x6dbb76cdd706])))) (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xddbb46cdd706])))
    (.tip ([0xd1b9b6cdd706]))) (.fork (.fork (.tip ([0xddbb46cdd706])) (.tip ([0x75bb76cdd706])))
    (.tip ([0xddb9b6cdd706])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6dbb76cdd706])) (.tip ([0xddbb46cdd706]))) (.fork (.tip ([0x6dbb76cdd706])) (.tip
    ([0xd1bb76cdd706])))) (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip
    ([0xddb9b6cdd706])))) (.fork (.fork (.fork (.tip ([0x75b9b6cdd706])) (.tip ([0x6dbb76cdd706])))
    (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1b9d6cdd706])))) (.fork (.fork (.tip
    ([0xd1b9b6cdd706])) (.tip ([0xd1b9d6cdd706]))) (.tip ([0xa9b9b6cdd706]))))) (.fork (.fork (.fork
    (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xa9b9d6cdd706]))) (.fork (.tip ([0x6dbb76cdd706]))
    (.tip ([0xd1bb76cdd706])))) (.fork (.fork (.tip ([0x6dbb76cdd706])) (.tip ([0xd1b9b6cdd706])))
    (.tip ([0x6dbb76cdd706])))) (.fork (.fork (.fork (.tip ([0xd1bb76cdd706])) (.tip
    ([0xd1b9b6cdd706]))) (.tip ([0xa9b9b6cdd706]))) (.fork (.fork (.tip ([0xd1bb76cdd706])) (.tip
    ([0xd1b9d6cdd706]))) (.tip ([0xa9b9b6cdd706])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x75b9b6cdd706])) (.tip ([0xa9b9b6cdd706]))) (.fork (.tip ([0xd1bb76cdd706])) (.tip
    ([0xddbaa6cdd706])))) (.fork (.fork (.tip ([0xddbaa6cdd706])) (.tip ([0x75bb76cdd706]))) (.tip
    ([0xd1b9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xd1baa6cdd706])) (.tip ([0xddbaa6cdd706])))
    (.tip ([0x6dbb76cdd706]))) (.fork (.fork (.tip ([0xa9b9b6cdd706])) (.tip ([0xd1baa6cdd706])))
    (.tip ([0xddb9b6cdd706]))))) (.fork (.fork (.fork (.fork (.tip ([0x75b9b6cdd706])) (.tip
    ([0xddbb46cdd706]))) (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xddb9d6cdd706])))) (.fork (.fork
    (.tip ([0x6dbb76cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip ([0xddb9b6cdd706])))) (.fork (.fork
    (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1baa6cdd706]))) (.tip ([0xddbb46cdd706]))) (.fork
    (.fork (.tip ([0x6dbb76cdd706])) (.tip ([0xddb9d6cdd706]))) (.tip ([0xd1bb76cdd706])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xddb9b6cdd706])))
    (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xa9b9b6cdd706])))) (.fork (.fork (.tip
    ([0xd1b9b6cdd706])) (.tip ([0xd1b9b6cdd706]))) (.tip ([0xddb9b6cdd706])))) (.fork (.fork (.fork
    (.tip ([0xd1baa6cdd706])) (.tip ([0xddbb46cdd706]))) (.fork (.tip ([0xddb9b6cdd706])) (.tip
    ([0xd1b9d6cdd706])))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip
    ([0xa9b9d6cdd706]))))) (.fork (.fork (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip
    ([0x75bb76cdd706]))) (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xa9bb76cdd706])))) (.fork (.fork
    (.tip ([0x75bb76cdd706])) (.tip ([0xddbb46cdd706]))) (.tip ([0xa9b9b6cdd706])))) (.fork (.fork
    (.fork (.tip ([0x75b9b6cdd706])) (.tip ([0xd1b9b6cdd706]))) (.tip ([0xd1b9b6cdd706]))) (.fork
    (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xddbaa6cdd706]))) (.tip ([0x75bb76cdd706])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x75b9b6cdd706])) (.tip ([0xddbb46cdd706]))) (.fork (.tip
    ([0xd1bb76cdd706])) (.tip ([0xd1baa6cdd706])))) (.fork (.fork (.tip ([0x6dbb76cdd706])) (.tip
    ([0xddbaa6cdd706]))) (.tip ([0xd1b9b6cdd706])))) (.fork (.fork (.fork (.tip ([0x6dbb76cdd706]))
    (.tip ([0xd1bb76cdd706]))) (.tip ([0xddb9b6cdd706]))) (.fork (.fork (.tip ([0xddbb46cdd706]))
    (.tip ([0xddb9d6cdd706]))) (.tip ([0x6dbb76cdd706]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xddb9b6cdd706])) (.tip ([0xddb9b6cdd706]))) (.fork (.tip ([0xddb9d6cdd706])) (.tip
    ([0xddb9d6cdd706])))) (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip
    ([0xa9b9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xddb9d6cdd706])) (.tip ([0xddbb46cdd706])))
    (.tip ([0xddbb46cdd706]))) (.fork (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xa9bb76cdd706])))
    (.tip ([0xd1b9b6cdd706]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddb9b6cdd706])) (.tip ([0xd1b9b6cdd706]))) (.fork (.tip ([0xddb9b6cdd706])) (.tip
    ([0xa9bb76cdd706])))) (.fork (.fork (.tip ([0xddbaa6cdd706])) (.tip ([0xd1baa6cdd706]))) (.tip
    ([0xddb9b6cdd706])))) (.fork (.fork (.fork (.tip ([0x75b9b6cdd706])) (.tip ([0xd1b9b6cdd706])))
    (.fork (.tip ([0x6dbb76cdd706])) (.tip ([0xd1b9d6cdd706])))) (.fork (.fork (.tip
    ([0xddb9b6cdd706])) (.tip ([0xddbb46cdd706]))) (.tip ([0xd1b9b6cdd706]))))) (.fork (.fork (.fork
    (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xa9bb76cdd706]))) (.fork (.tip ([0x6dbb76cdd706]))
    (.tip ([0xd1bb76cdd706])))) (.fork (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xddbb46cdd706])))
    (.tip ([0xddb9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xddb9d6cdd706])) (.tip
    ([0xd1b9b6cdd706]))) (.tip ([0xddb9d6cdd706]))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip
    ([0xddb9d6cdd706]))) (.tip ([0xa9b9b6cdd706])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x75bb76cdd706])) (.tip ([0xd1b9b6cdd706]))) (.fork (.tip ([0xd1bb76cdd706])) (.tip
    ([0xddbaa6cdd706])))) (.fork (.fork (.tip ([0xa9b9b6cdd706])) (.tip ([0x75bb76cdd706]))) (.tip
    ([0xd1b9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xddbaa6cdd706])))
    (.tip ([0xddb9b6cdd706]))) (.fork (.fork (.tip ([0xa9b9b6cdd706])) (.tip ([0xddbaa6cdd706])))
    (.tip ([0xddb9b6cdd706]))))) (.fork (.fork (.fork (.fork (.tip ([0xddb9d6cdd706])) (.tip
    ([0x75bb76cdd706]))) (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1b9d6cdd706])))) (.fork (.fork
    (.tip ([0x75bb76cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip ([0xddb9b6cdd706])))) (.fork (.fork
    (.fork (.tip ([0xa9b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip ([0xddbb46cdd706]))) (.fork
    (.fork (.tip ([0xa9bb76cdd706])) (.tip ([0xddb9d6cdd706]))) (.tip ([0xd1b9d6cdd706])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xddb9b6cdd706])))
    (.fork (.tip ([0x75bb76cdd706])) (.tip ([0xd1b9b6cdd706])))) (.fork (.fork (.tip
    ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip ([0xa9bb76cdd706])))) (.fork (.fork (.fork
    (.tip ([0xddb9d6cdd706])) (.tip ([0xd1bb76cdd706]))) (.fork (.tip ([0xd1b9b6cdd706])) (.tip
    ([0xd1b9d6cdd706])))) (.fork (.fork (.tip ([0xa9bb76cdd706])) (.tip ([0xddbb46cdd706]))) (.tip
    ([0xd1b9d6cdd706]))))) (.fork (.fork (.fork (.fork (.tip ([0xa9b9b6cdd706])) (.tip
    ([0x75bb76cdd706]))) (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xa9bb76cdd706])))) (.fork (.fork
    (.tip ([0xddb9b6cdd706])) (.tip ([0xa9bb76cdd706]))) (.tip ([0x6dbb76cdd706])))) (.fork (.fork
    (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1b9b6cdd706]))) (.tip ([0xd1b9b6cdd706]))) (.fork
    (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xddbaa6cdd706]))) (.tip ([0x75bb76cdd706])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0x75bb76cdd706]))) (.fork (.tip
    ([0xddbb46cdd706])) (.tip ([0xd1baa6cdd706])))) (.fork (.fork (.tip ([0xa9bb76cdd706])) (.tip
    ([0xa9bb76cdd706]))) (.tip ([0xa9b9b6cdd706])))) (.fork (.fork (.fork (.tip ([0x6dbb76cdd706]))
    (.tip ([0xddbb46cdd706]))) (.tip ([0xddb9b6cdd706]))) (.fork (.fork (.tip ([0xddb9b6cdd706]))
    (.tip ([0xd1b9d6cdd706]))) (.tip ([0x6dbb76cdd706]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xd1b9b6cdd706])) (.tip ([0xddbb46cdd706]))) (.fork (.tip ([0xddb9d6cdd706])) (.tip
    ([0xd1b9d6cdd706])))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1b9d6cdd706]))) (.tip
    ([0xd1b9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xddbb46cdd706])))
    (.tip ([0xddbb46cdd706]))) (.fork (.fork (.tip ([0xddbb46cdd706])) (.tip ([0xddbaa6cdd706])))
    (.tip ([0x75bb76cdd706])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x6dbb76cdd706])) (.tip ([0xddbb46cdd706]))) (.fork (.tip ([0xddb9d6cdd706])) (.tip
    ([0xd1bb76cdd706])))) (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xa9bb76cdd706]))) (.tip
    ([0xddb9b6cdd706])))) (.fork (.fork (.fork (.tip ([0x75bb76cdd706])) (.tip ([0xd1b9b6cdd706])))
    (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1b9d6cdd706])))) (.fork (.fork (.tip
    ([0xd1b9b6cdd706])) (.tip ([0xddbb46cdd706]))) (.tip ([0xd1bb76cdd706]))))) (.fork (.fork (.fork
    (.fork (.tip ([0x75b9b6cdd706])) (.tip ([0xddb9d6cdd706]))) (.fork (.tip ([0xd1bb76cdd706]))
    (.tip ([0xddbb46cdd706])))) (.fork (.fork (.tip ([0x6dbb76cdd706])) (.tip ([0xddb9b6cdd706])))
    (.tip ([0xddb9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xd1bb76cdd706])) (.tip
    ([0xd1b9b6cdd706]))) (.tip ([0xa9b9d6cdd706]))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip
    ([0xa9b9d6cdd706]))) (.tip ([0xd1b9b6cdd706])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd1b9b6cdd706])) (.tip ([0xddbb46cdd706]))) (.fork (.tip ([0xd1bb76cdd706])) (.tip
    ([0xddbb46cdd706])))) (.fork (.fork (.tip ([0xa9b9b6cdd706])) (.tip ([0x75bb76cdd706]))) (.tip
    ([0xd1bb76cdd706])))) (.fork (.fork (.fork (.tip ([0xddb9d6cdd706])) (.tip ([0xa9bb76cdd706])))
    (.tip ([0xddb9b6cdd706]))) (.fork (.fork (.tip ([0xa9bb76cdd706])) (.tip ([0xa9bb76cdd706])))
    (.tip ([0xd1b9d6cdd706]))))) (.fork (.fork (.fork (.fork (.tip ([0xd1bb76cdd706])) (.tip
    ([0xddbb46cdd706]))) (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xddb9d6cdd706])))) (.fork (.fork
    (.tip ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip ([0x6dbb76cdd706])))) (.fork (.fork
    (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip ([0xddb9b6cdd706]))) (.fork
    (.fork (.tip ([0xa9bb76cdd706])) (.tip ([0xddb9d6cdd706]))) (.tip ([0xd1b9b6cdd706])))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0xddb9d6cdd706])) (.tip ([0xd1b9b6cdd706])))
    (.fork (.tip ([0xddbb46cdd706])) (.tip ([0xa9b9b6cdd706])))) (.fork (.fork (.tip
    ([0x6dbb76cdd706])) (.tip ([0xa9bb76cdd706]))) (.tip ([0xddb9b6cdd706])))) (.fork (.fork (.fork
    (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip ([0xddb9b6cdd706]))) (.fork (.fork
    (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip ([0xd1b9b6cdd706]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xa9b9b6cdd706])) (.tip ([0xddb9d6cdd706]))) (.fork (.tip
    ([0xd1b9b6cdd706])) (.tip ([0xddbaa6cdd706])))) (.fork (.fork (.tip ([0x75b9b6cdd706])) (.tip
    ([0xddbaa6cdd706]))) (.tip ([0xa9b9b6cdd706])))) (.fork (.fork (.fork (.tip ([0x75b9b6cdd706]))
    (.tip ([0xd1bb76cdd706]))) (.tip ([0xd1b9b6cdd706]))) (.fork (.fork (.tip ([0xddbaa6cdd706]))
    (.tip ([0xddbaa6cdd706]))) (.tip ([0xa9b9d6cdd706])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xd1b9b6cdd706])) (.tip ([0xddbb46cdd706]))) (.fork (.tip ([0xddbaa6cdd706])) (.tip
    ([0xd1baa6cdd706])))) (.fork (.fork (.tip ([0xddbb46cdd706])) (.tip ([0xa9bb76cdd706]))) (.tip
    ([0xd1b9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xa9bb76cdd706])) (.tip ([0xd1bb76cdd706])))
    (.tip ([0xddb9b6cdd706]))) (.fork (.fork (.tip ([0xa9b9b6cdd706])) (.tip ([0xd1b9d6cdd706])))
    (.tip ([0xd1b9b6cdd706]))))) (.fork (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip
    ([0x6dbb76cdd706]))) (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xa9b9d6cdd706])))) (.fork (.fork
    (.tip ([0xddb9b6cdd706])) (.tip ([0xa9bb76cdd706]))) (.tip ([0xddb9b6cdd706])))) (.fork (.fork
    (.fork (.tip ([0xddbaa6cdd706])) (.tip ([0xddbaa6cdd706]))) (.tip ([0xd1bb76cdd706]))) (.fork
    (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1baa6cdd706]))) (.tip ([0xddb9b6cdd706]))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x6dbb76cdd706])) (.tip
    ([0xd1b9b6cdd706]))) (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xa9bb76cdd706])))) (.fork (.fork
    (.tip ([0xd1baa6cdd706])) (.tip ([0xd1baa6cdd706]))) (.tip ([0xd1bb76cdd706])))) (.fork (.fork
    (.fork (.tip ([0xd1b9d6cdd706])) (.tip ([0xddb9b6cdd706]))) (.fork (.tip ([0xd1b9b6cdd706]))
    (.tip ([0xddb9d6cdd706])))) (.fork (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xd1bb76cdd706])))
    (.tip ([0x6dbb76cdd706]))))) (.fork (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip
    ([0xddbb46cdd706]))) (.fork (.tip ([0xd1baa6cdd706])) (.tip ([0xddbb46cdd706])))) (.fork (.fork
    (.tip ([0xd1bb76cdd706])) (.tip ([0xddbb46cdd706]))) (.tip ([0xd1b9b6cdd706])))) (.fork (.fork
    (.fork (.tip ([0xd1baa6cdd706])) (.tip ([0xd1b9b6cdd706]))) (.tip ([0xd1bb76cdd706]))) (.fork
    (.fork (.tip ([0xa9b9b6cdd706])) (.tip ([0xddb9d6cdd706]))) (.tip ([0xa9b9b6cdd706])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x75bb76cdd706])) (.tip ([0xddb9b6cdd706]))) (.fork (.tip
    ([0xd1bb76cdd706])) (.tip ([0xd1bb76cdd706])))) (.fork (.fork (.tip ([0xa9b9b6cdd706])) (.tip
    ([0xa9b9d6cdd706]))) (.tip ([0xddb9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xd1b9b6cdd706]))
    (.tip ([0xddbaa6cdd706]))) (.tip ([0xd1b9b6cdd706]))) (.fork (.fork (.tip ([0xa9bb76cdd706]))
    (.tip ([0xd1baa6cdd706]))) (.tip ([0xa9b9b6cdd706]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xd1b9b6cdd706])) (.tip ([0x75bb76cdd706]))) (.fork (.tip ([0xddb9b6cdd706])) (.tip
    ([0xd1baa6cdd706])))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip
    ([0xd1bb76cdd706])))) (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706])))
    (.tip ([0xddbb46cdd706]))) (.fork (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xd1b9d6cdd706])))
    (.tip ([0xa9b9d6cdd706]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.fork (.tip ([0x75bb76cdd706])) (.tip
    ([0xd1b9b6cdd706])))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip
    ([0xddbaa6cdd706])))) (.fork (.fork (.fork (.tip ([0xddb9d6cdd706])) (.tip ([0xd1bb76cdd706])))
    (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xddb9d6cdd706])))) (.fork (.fork (.tip
    ([0xa9b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip ([0xd1b9d6cdd706]))))) (.fork (.fork (.fork
    (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1b9d6cdd706]))) (.fork (.tip ([0xddb9b6cdd706]))
    (.tip ([0xd1bb76cdd706])))) (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1b9b6cdd706])))
    (.tip ([0xd1b9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip
    ([0xddb9b6cdd706]))) (.tip ([0xddb9b6cdd706]))) (.fork (.fork (.tip ([0xa9bb76cdd706])) (.tip
    ([0xd1baa6cdd706]))) (.tip ([0xd1b9b6cdd706])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.fork (.tip ([0xddbb46cdd706])) (.tip
    ([0xd1baa6cdd706])))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xa9bb76cdd706]))) (.tip
    ([0xa9b9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706])))
    (.tip ([0xd1b9b6cdd706]))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xddb9d6cdd706])))
    (.tip ([0xddb9b6cdd706]))))) (.fork (.fork (.fork (.fork (.tip ([0xa9b9b6cdd706])) (.tip
    ([0xd1bb76cdd706]))) (.fork (.tip ([0xd1b9d6cdd706])) (.tip ([0xa9b9d6cdd706])))) (.fork (.fork
    (.tip ([0xd1b9b6cdd706])) (.tip ([0xddb9d6cdd706]))) (.tip ([0xd1b9b6cdd706])))) (.fork (.fork
    (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xddbb46cdd706]))) (.tip ([0xd1bb76cdd706]))) (.fork
    (.fork (.tip ([0xa9bb76cdd706])) (.tip ([0xddbaa6cdd706]))) (.tip ([0xddb9b6cdd706]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x6dbb76cdd706])) (.tip
    ([0xd1bb76cdd706]))) (.fork (.tip ([0xd1b9d6cdd706])) (.tip ([0xd1bb76cdd706])))) (.fork (.fork
    (.tip ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip ([0xddb9b6cdd706])))) (.fork (.fork
    (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xddb9b6cdd706]))) (.fork (.tip ([0xddb9b6cdd706]))
    (.tip ([0xa9b9d6cdd706])))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1bb76cdd706])))
    (.tip ([0xa9b9b6cdd706]))))) (.fork (.fork (.fork (.fork (.tip ([0x6dbb76cdd706])) (.tip
    ([0xd1b9d6cdd706]))) (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1bb76cdd706])))) (.fork (.fork
    (.tip ([0x6dbb76cdd706])) (.tip ([0xddb9b6cdd706]))) (.tip ([0xd1bb76cdd706])))) (.fork (.fork
    (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xddb9b6cdd706]))) (.tip ([0xa9b9b6cdd706]))) (.fork
    (.fork (.tip ([0xa9b9b6cdd706])) (.tip ([0xddb9d6cdd706]))) (.tip ([0xddb9b6cdd706])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1b9b6cdd706]))) (.fork (.tip
    ([0xd1bb76cdd706])) (.tip ([0xd1baa6cdd706])))) (.fork (.fork (.tip ([0xd1baa6cdd706])) (.tip
    ([0xd1bb76cdd706]))) (.tip ([0x6dbb76cdd706])))) (.fork (.fork (.fork (.tip ([0xd1baa6cdd706]))
    (.tip ([0xd1baa6cdd706]))) (.tip ([0xddb9b6cdd706]))) (.fork (.fork (.tip ([0xd1b9b6cdd706]))
    (.tip ([0xa9bb76cdd706]))) (.tip ([0xd1b9b6cdd706]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x75bb76cdd706])) (.tip ([0xd1bb76cdd706]))) (.fork (.tip ([0xd1b9b6cdd706])) (.tip
    ([0xd1b9d6cdd706])))) (.fork (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip
    ([0xd1b9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706])))
    (.tip ([0xddbb46cdd706]))) (.fork (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xddb9d6cdd706])))
    (.tip ([0xd1b9b6cdd706]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd1b9b6cdd706])) (.tip ([0xddb9b6cdd706]))) (.fork (.tip ([0xddbb46cdd706])) (.tip
    ([0xa9b9b6cdd706])))) (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1b9b6cdd706]))) (.tip
    ([0xddb9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706])))
    (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1b9d6cdd706])))) (.fork (.fork (.tip
    ([0xd1b9b6cdd706])) (.tip ([0xddbb46cdd706]))) (.tip ([0x75b9b6cdd706]))))) (.fork (.fork (.fork
    (.fork (.tip ([0xa9b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.fork (.tip ([0xd1b9b6cdd706]))
    (.tip ([0xd1bb76cdd706])))) (.fork (.fork (.tip ([0x75b9b6cdd706])) (.tip ([0xd1bb76cdd706])))
    (.tip ([0xd1b9b6cdd706])))) (.fork (.fork (.fork (.tip ([0x75b9b6cdd706])) (.tip
    ([0xddbb46cdd706]))) (.tip ([0x75b9b6cdd706]))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip
    ([0xddbaa6cdd706]))) (.tip ([0x75bb76cdd706])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xd1b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.fork (.tip ([0xddbaa6cdd706])) (.tip
    ([0xddbaa6cdd706])))) (.fork (.fork (.tip ([0x6dbb76cdd706])) (.tip ([0xa9bb76cdd706]))) (.tip
    ([0xa9b9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xddbaa6cdd706])) (.tip ([0xd1bb76cdd706])))
    (.tip ([0xd1b9b6cdd706]))) (.fork (.fork (.tip ([0xa9b9b6cdd706])) (.tip ([0xddb9d6cdd706])))
    (.tip ([0xddb9b6cdd706]))))) (.fork (.fork (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip
    ([0xddb9b6cdd706]))) (.fork (.tip ([0xd1b9d6cdd706])) (.tip ([0xa9b9d6cdd706])))) (.fork (.fork
    (.tip ([0xd1b9b6cdd706])) (.tip ([0x75bb76cdd706]))) (.tip ([0xddb9b6cdd706])))) (.fork (.fork
    (.fork (.tip ([0xddbaa6cdd706])) (.tip ([0xa9bb76cdd706]))) (.tip ([0xd1bb76cdd706]))) (.fork
    (.fork (.tip ([0x6dbb76cdd706])) (.tip ([0xddbaa6cdd706]))) (.tip ([0xddb9b6cdd706])))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x6dbb76cdd706])) (.tip
    ([0xd1b9b6cdd706]))) (.fork (.tip ([0x6dbb76cdd706])) (.tip ([0xa9bb76cdd706])))) (.fork (.fork
    (.tip ([0xd1baa6cdd706])) (.tip ([0xd1baa6cdd706]))) (.tip ([0xd1b9b6cdd706])))) (.fork (.fork
    (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0x6dbb76cdd706]))) (.fork (.tip ([0xddb9b6cdd706]))
    (.tip ([0xa9b9d6cdd706])))) (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1b9d6cdd706])))
    (.tip ([0xd1b9b6cdd706]))))) (.fork (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip
    ([0xa9bb76cdd706]))) (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xddbb46cdd706])))) (.fork (.fork
    (.tip ([0xd1bb76cdd706])) (.tip ([0xd1b9b6cdd706]))) (.tip ([0xd1b9b6cdd706])))) (.fork (.fork
    (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xddb9b6cdd706]))) (.tip ([0xd1b9d6cdd706]))) (.fork
    (.fork (.tip ([0xa9bb76cdd706])) (.tip ([0xddb9d6cdd706]))) (.tip ([0xa9b9b6cdd706])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x75b9b6cdd706])) (.tip ([0xddb9b6cdd706]))) (.fork (.tip
    ([0xd1bb76cdd706])) (.tip ([0xd1baa6cdd706])))) (.fork (.fork (.tip ([0xa9bb76cdd706])) (.tip
    ([0xd1bb76cdd706]))) (.tip ([0xddb9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xddbaa6cdd706]))
    (.tip ([0xd1baa6cdd706]))) (.tip ([0xd1b9b6cdd706]))) (.fork (.fork (.tip ([0xd1b9b6cdd706]))
    (.tip ([0xddbaa6cdd706]))) (.tip ([0xd1b9b6cdd706]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x75b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.fork (.tip ([0x6dbb76cdd706])) (.tip
    ([0xd1b9d6cdd706])))) (.fork (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xddbb46cdd706]))) (.tip
    ([0xd1b9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xa9b9b6cdd706])) (.tip ([0xd1baa6cdd706])))
    (.tip ([0xddbb46cdd706]))) (.fork (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xd1b9d6cdd706])))
    (.tip ([0xd1bb76cdd706]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddb9b6cdd706])) (.tip ([0xd1b9b6cdd706]))) (.fork (.tip ([0x75bb76cdd706])) (.tip
    ([0xa9b9b6cdd706])))) (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xa9bb76cdd706]))) (.tip
    ([0xddb9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xddbaa6cdd706])) (.tip ([0xddbb46cdd706])))
    (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xddbb46cdd706])))) (.fork (.fork (.tip
    ([0xd1b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip ([0xd1b9d6cdd706]))))) (.fork (.fork (.fork
    (.fork (.tip ([0xa9b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.fork (.tip ([0x6dbb76cdd706]))
    (.tip ([0xd1bb76cdd706])))) (.fork (.fork (.tip ([0x75bb76cdd706])) (.tip ([0xddbb46cdd706])))
    (.tip ([0xd1bb76cdd706])))) (.fork (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip
    ([0xddb9b6cdd706]))) (.tip ([0x75b9b6cdd706]))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip
    ([0xddbaa6cdd706]))) (.tip ([0x75bb76cdd706])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0x75b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.fork (.tip ([0x6dbb76cdd706])) (.tip
    ([0xddbaa6cdd706])))) (.fork (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip
    ([0xa9b9b6cdd706])))) (.fork (.fork (.fork (.tip ([0x6dbb76cdd706])) (.tip ([0xd1bb76cdd706])))
    (.tip ([0xd1b9b6cdd706]))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xddb9d6cdd706])))
    (.tip ([0x6dbb76cdd706]))))) (.fork (.fork (.fork (.fork (.tip ([0xa9b9d6cdd706])) (.tip
    ([0xd1bb76cdd706]))) (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xddb9d6cdd706])))) (.fork (.fork
    (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip ([0xa9b9b6cdd706])))) (.fork (.fork
    (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip ([0xddbb46cdd706]))) (.fork
    (.fork (.tip ([0xddbb46cdd706])) (.tip ([0xa9bb76cdd706]))) (.tip ([0xd1b9b6cdd706]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x6dbb76cdd706])) (.tip
    ([0xd1bb76cdd706]))) (.fork (.tip ([0xddb9d6cdd706])) (.tip ([0xd1bb76cdd706])))) (.fork (.fork
    (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip ([0x6dbb76cdd706])))) (.fork (.fork
    (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xddbb46cdd706]))) (.fork (.tip ([0xddb9b6cdd706]))
    (.tip ([0xddb9d6cdd706])))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xddbb46cdd706])))
    (.tip ([0xd1bb76cdd706]))))) (.fork (.fork (.fork (.fork (.tip ([0x75b9b6cdd706])) (.tip
    ([0xd1b9d6cdd706]))) (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706])))) (.fork (.fork
    (.tip ([0xddb9b6cdd706])) (.tip ([0xd1b9b6cdd706]))) (.tip ([0xd1b9b6cdd706])))) (.fork (.fork
    (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xa9b9b6cdd706]))) (.tip ([0xddb9b6cdd706]))) (.fork
    (.fork (.tip ([0xa9b9b6cdd706])) (.tip ([0xa9b9d6cdd706]))) (.tip ([0xd1b9b6cdd706])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xddbb46cdd706]))) (.fork (.tip
    ([0xddbb46cdd706])) (.tip ([0xddbb46cdd706])))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip
    ([0xd1bb76cdd706]))) (.tip ([0xddb9b6cdd706])))) (.fork (.fork (.fork (.tip ([0x6dbb76cdd706]))
    (.tip ([0xa9bb76cdd706]))) (.tip ([0xd1b9b6cdd706]))) (.fork (.fork (.tip ([0xddbaa6cdd706]))
    (.tip ([0xd1baa6cdd706]))) (.tip ([0xa9b9d6cdd706]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xa9b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.fork (.tip ([0xd1b9b6cdd706])) (.tip
    ([0xd1b9d6cdd706])))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xddb9d6cdd706]))) (.tip
    ([0x6dbb76cdd706])))) (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706])))
    (.tip ([0xddb9b6cdd706]))) (.fork (.fork (.tip ([0xddbb46cdd706])) (.tip ([0xd1b9d6cdd706])))
    (.tip ([0xddb9b6cdd706]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xddb9b6cdd706])) (.tip ([0xd1b9b6cdd706]))) (.fork (.tip ([0xddbb46cdd706])) (.tip
    ([0xd1b9b6cdd706])))) (.fork (.fork (.tip ([0xddbaa6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip
    ([0xddb9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xddbaa6cdd706])))
    (.tip ([0xd1b9b6cdd706]))) (.fork (.fork (.tip ([0xd1bb76cdd706])) (.tip ([0xddbaa6cdd706])))
    (.tip ([0xd1b9b6cdd706]))))) (.fork (.fork (.fork (.fork (.tip ([0xa9b9b6cdd706])) (.tip
    ([0xddb9d6cdd706]))) (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xddbaa6cdd706])))) (.fork (.fork
    (.tip ([0x75b9b6cdd706])) (.tip ([0xd1baa6cdd706]))) (.tip ([0xd1b9b6cdd706])))) (.fork (.fork
    (.fork (.tip ([0x75b9b6cdd706])) (.tip ([0xd1b9b6cdd706]))) (.tip ([0xddbaa6cdd706]))) (.fork
    (.fork (.tip ([0xd1baa6cdd706])) (.tip ([0xddbaa6cdd706]))) (.tip ([0xd1b9d6cdd706])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0xddb9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.fork (.tip
    ([0xd1baa6cdd706])) (.tip ([0xddbb46cdd706])))) (.fork (.fork (.tip ([0xddbb46cdd706])) (.tip
    ([0xd1bb76cdd706]))) (.tip ([0xa9bb76cdd706])))) (.fork (.fork (.fork (.tip ([0xa9bb76cdd706]))
    (.tip ([0xd1bb76cdd706]))) (.tip ([0xd1b9b6cdd706]))) (.fork (.fork (.tip ([0xa9b9b6cdd706]))
    (.tip ([0xddb9d6cdd706]))) (.tip ([0xddb9b6cdd706]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xd1b9b6cdd706])) (.tip ([0xddb9b6cdd706]))) (.fork (.tip ([0xddb9b6cdd706])) (.tip
    ([0xddb9d6cdd706])))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xd1bb76cdd706]))) (.tip
    ([0xddb9b6cdd706])))) (.fork (.fork (.fork (.tip ([0xd1baa6cdd706])) (.tip ([0xd1baa6cdd706])))
    (.tip ([0xd1bb76cdd706]))) (.fork (.fork (.tip ([0xd1b9b6cdd706])) (.tip ([0xddbaa6cdd706])))
    (.tip ([0xd1b9b6cdd706])))))))))))) r)
  first r := Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 0) (.tip 1328)) (.fork (.tip 659) (.tip 2030))) (.fork (.fork (.tip 329) (.tip 1678))
    (.tip 1003))) (.fork (.fork (.fork (.tip 161) (.tip 1504)) (.fork (.tip 837) (.tip 2198)))
    (.fork (.fork (.tip 497) (.tip 1855)) (.tip 1172)))) (.fork (.fork (.fork (.fork (.tip 87) (.tip
    1413)) (.fork (.tip 752) (.tip 2112))) (.fork (.fork (.tip 412) (.tip 1767)) (.tip 1090)))
    (.fork (.fork (.fork (.tip 246) (.tip 1594)) (.tip 918)) (.fork (.fork (.tip 574) (.tip 1944))
    (.tip 1250))))) (.fork (.fork (.fork (.fork (.fork (.tip 47) (.tip 1369)) (.fork (.tip 705)
    (.tip 2070))) (.fork (.fork (.tip 372) (.tip 1721)) (.tip 1050))) (.fork (.fork (.fork (.tip
    202) (.tip 1549)) (.tip 877)) (.fork (.fork (.tip 535) (.tip 1901)) (.tip 1209)))) (.fork (.fork
    (.fork (.fork (.tip 124) (.tip 1457)) (.fork (.tip 795) (.tip 2160))) (.fork (.fork (.tip 457)
    (.tip 1809)) (.tip 1130))) (.fork (.fork (.fork (.tip 286) (.tip 1633)) (.tip 956)) (.fork
    (.fork (.tip 612) (.tip 1986)) (.tip 1288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    24) (.tip 1348)) (.fork (.tip 681) (.tip 2053))) (.fork (.fork (.tip 350) (.tip 1699)) (.tip
    1026))) (.fork (.fork (.fork (.tip 180) (.tip 1525)) (.fork (.tip 858) (.tip 2216))) (.fork
    (.fork (.tip 517) (.tip 1877)) (.tip 1192)))) (.fork (.fork (.fork (.fork (.tip 108) (.tip
    1434)) (.fork (.tip 774) (.tip 2136))) (.fork (.fork (.tip 436) (.tip 1788)) (.tip 1111)))
    (.fork (.fork (.fork (.tip 268) (.tip 1613)) (.tip 938)) (.fork (.fork (.tip 592) (.tip 1964))
    (.tip 1268))))) (.fork (.fork (.fork (.fork (.fork (.tip 67) (.tip 1389)) (.fork (.tip 729)
    (.tip 2092))) (.fork (.fork (.tip 390) (.tip 1743)) (.tip 1072))) (.fork (.fork (.fork (.tip
    222) (.tip 1570)) (.tip 898)) (.fork (.fork (.tip 555) (.tip 1922)) (.tip 1227)))) (.fork (.fork
    (.fork (.fork (.tip 143) (.tip 1480)) (.fork (.tip 815) (.tip 2179))) (.fork (.fork (.tip 479)
    (.tip 1833)) (.tip 1152))) (.fork (.fork (.fork (.tip 308) (.tip 1655)) (.tip 980)) (.fork
    (.fork (.tip 636) (.tip 2007)) (.tip 1307))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 12) (.tip 1336)) (.fork (.tip 670) (.tip 2041))) (.fork (.fork (.tip 339) (.tip
    1687)) (.tip 1014))) (.fork (.fork (.fork (.tip 170) (.tip 1514)) (.fork (.tip 848) (.tip
    2207))) (.fork (.fork (.tip 509) (.tip 1866)) (.tip 1182)))) (.fork (.fork (.fork (.fork (.tip
    98) (.tip 1425)) (.fork (.tip 763) (.tip 2124))) (.fork (.fork (.tip 424) (.tip 1778)) (.tip
    1100))) (.fork (.fork (.fork (.tip 256) (.tip 1604)) (.tip 929)) (.fork (.fork (.tip 583) (.tip
    1955)) (.tip 1259))))) (.fork (.fork (.fork (.fork (.fork (.tip 57) (.tip 1379)) (.fork (.tip
    717) (.tip 2081))) (.fork (.fork (.tip 381) (.tip 1731)) (.tip 1061))) (.fork (.fork (.fork
    (.tip 212) (.tip 1559)) (.tip 887)) (.fork (.fork (.tip 545) (.tip 1912)) (.tip 1218)))) (.fork
    (.fork (.fork (.fork (.tip 133) (.tip 1468)) (.fork (.tip 807) (.tip 2169))) (.fork (.fork (.tip
    468) (.tip 1821)) (.tip 1141))) (.fork (.fork (.fork (.tip 296) (.tip 1644)) (.tip 968)) (.fork
    (.fork (.tip 624) (.tip 1996)) (.tip 1297)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    36) (.tip 1359)) (.fork (.tip 693) (.tip 2062))) (.fork (.fork (.tip 361) (.tip 1711)) (.tip
    1038))) (.fork (.fork (.fork (.tip 192) (.tip 1537)) (.fork (.tip 866) (.tip 2226))) (.fork
    (.fork (.tip 526) (.tip 1889)) (.tip 1201)))) (.fork (.fork (.fork (.fork (.tip 116) (.tip
    1445)) (.fork (.tip 786) (.tip 2148))) (.fork (.fork (.tip 448) (.tip 1798)) (.tip 1122)))
    (.fork (.fork (.fork (.tip 278) (.tip 1623)) (.tip 947)) (.fork (.fork (.tip 602) (.tip 1974))
    (.tip 1278))))) (.fork (.fork (.fork (.fork (.fork (.tip 78) (.tip 1401)) (.fork (.tip 741)
    (.tip 2102))) (.fork (.fork (.tip 400) (.tip 1755)) (.tip 1081))) (.fork (.fork (.fork (.tip
    234) (.tip 1582)) (.tip 908)) (.fork (.fork (.tip 565) (.tip 1933)) (.tip 1239)))) (.fork (.fork
    (.fork (.fork (.tip 151) (.tip 1492)) (.fork (.tip 826) (.tip 2188))) (.fork (.fork (.tip 487)
    (.tip 1843)) (.tip 1161))) (.fork (.fork (.fork (.tip 318) (.tip 1667)) (.tip 991)) (.fork
    (.fork (.tip 648) (.tip 2019)) (.tip 1318)))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 6) (.tip 1332)) (.fork (.tip 664) (.tip 2035))) (.fork (.fork (.tip 334)
    (.tip 1683)) (.tip 1009))) (.fork (.fork (.fork (.tip 166) (.tip 1509)) (.fork (.tip 842) (.tip
    2203))) (.fork (.fork (.tip 503) (.tip 1861)) (.tip 1178)))) (.fork (.fork (.fork (.fork (.tip
    93) (.tip 1419)) (.fork (.tip 757) (.tip 2118))) (.fork (.fork (.tip 418) (.tip 1773)) (.tip
    1095))) (.fork (.fork (.fork (.tip 250) (.tip 1599)) (.tip 924)) (.fork (.fork (.tip 578) (.tip
    1949)) (.tip 1255))))) (.fork (.fork (.fork (.fork (.fork (.tip 52) (.tip 1374)) (.fork (.tip
    711) (.tip 2076))) (.fork (.fork (.tip 376) (.tip 1725)) (.tip 1056))) (.fork (.fork (.fork
    (.tip 207) (.tip 1554)) (.tip 882)) (.fork (.fork (.tip 541) (.tip 1906)) (.tip 1213)))) (.fork
    (.fork (.fork (.fork (.tip 128) (.tip 1462)) (.fork (.tip 801) (.tip 2165))) (.fork (.fork (.tip
    462) (.tip 1815)) (.tip 1136))) (.fork (.fork (.fork (.tip 292) (.tip 1639)) (.tip 962)) (.fork
    (.fork (.tip 618) (.tip 1991)) (.tip 1292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    30) (.tip 1354)) (.fork (.tip 687) (.tip 2058))) (.fork (.fork (.tip 355) (.tip 1705)) (.tip
    1032))) (.fork (.fork (.fork (.tip 186) (.tip 1531)) (.fork (.tip 862) (.tip 2221))) (.fork
    (.fork (.tip 521) (.tip 1883)) (.tip 1197)))) (.fork (.fork (.fork (.fork (.tip 112) (.tip
    1439)) (.fork (.tip 780) (.tip 2142))) (.fork (.fork (.tip 442) (.tip 1792)) (.tip 1116)))
    (.fork (.fork (.fork (.tip 273) (.tip 1618)) (.tip 943)) (.fork (.fork (.tip 597) (.tip 1968))
    (.tip 1272))))) (.fork (.fork (.fork (.fork (.fork (.tip 73) (.tip 1395)) (.fork (.tip 735)
    (.tip 2097))) (.fork (.fork (.tip 394) (.tip 1749)) (.tip 1077))) (.fork (.fork (.fork (.tip
    228) (.tip 1576)) (.tip 903)) (.fork (.fork (.tip 560) (.tip 1928)) (.tip 1233)))) (.fork (.fork
    (.fork (.fork (.tip 147) (.tip 1486)) (.fork (.tip 820) (.tip 2183))) (.fork (.fork (.tip 483)
    (.tip 1838)) (.tip 1157))) (.fork (.fork (.fork (.tip 313) (.tip 1661)) (.tip 985)) (.fork
    (.fork (.tip 642) (.tip 2013)) (.tip 1313))))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 18) (.tip 1342)) (.fork (.tip 675) (.tip 2047))) (.fork (.fork (.tip 345) (.tip
    1693)) (.tip 1020))) (.fork (.fork (.fork (.tip 174) (.tip 1520)) (.fork (.tip 853) (.tip
    2211))) (.fork (.fork (.tip 513) (.tip 1871)) (.tip 1186)))) (.fork (.fork (.fork (.fork (.tip
    104) (.tip 1429)) (.fork (.tip 768) (.tip 2130))) (.fork (.fork (.tip 430) (.tip 1783)) (.tip
    1106))) (.fork (.fork (.fork (.tip 262) (.tip 1609)) (.tip 933)) (.fork (.fork (.tip 588) (.tip
    1960)) (.tip 1264))))) (.fork (.fork (.fork (.fork (.fork (.tip 62) (.tip 1383)) (.fork (.tip
    723) (.tip 2086))) (.fork (.fork (.tip 386) (.tip 1737)) (.tip 1066))) (.fork (.fork (.fork
    (.tip 216) (.tip 1564)) (.tip 893)) (.fork (.fork (.tip 549) (.tip 1917)) (.tip 1223)))) (.fork
    (.fork (.fork (.fork (.tip 138) (.tip 1474)) (.fork (.tip 811) (.tip 2174))) (.fork (.fork (.tip
    474) (.tip 1827)) (.tip 1146))) (.fork (.fork (.fork (.tip 302) (.tip 1649)) (.tip 974)) (.fork
    (.fork (.tip 630) (.tip 2002)) (.tip 1302)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    41) (.tip 1365)) (.fork (.tip 699) (.tip 2066))) (.fork (.fork (.tip 366) (.tip 1715)) (.tip
    1044))) (.fork (.fork (.fork (.tip 197) (.tip 1543)) (.tip 872)) (.fork (.fork (.tip 530) (.tip
    1895)) (.tip 1205)))) (.fork (.fork (.fork (.fork (.tip 120) (.tip 1451)) (.fork (.tip 790)
    (.tip 2154))) (.fork (.fork (.tip 453) (.tip 1804)) (.tip 1126))) (.fork (.fork (.fork (.tip
    282) (.tip 1628)) (.tip 951)) (.fork (.fork (.tip 607) (.tip 1980)) (.tip 1284))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 82) (.tip 1407)) (.fork (.tip 747) (.tip 2107))) (.fork (.fork
    (.tip 406) (.tip 1761)) (.tip 1085))) (.fork (.fork (.fork (.tip 240) (.tip 1588)) (.tip 913))
    (.fork (.fork (.tip 570) (.tip 1939)) (.tip 1245)))) (.fork (.fork (.fork (.fork (.tip 156)
    (.tip 1498)) (.fork (.tip 831) (.tip 2193))) (.fork (.fork (.tip 492) (.tip 1849)) (.tip 1166)))
    (.fork (.fork (.fork (.tip 324) (.tip 1673)) (.tip 997)) (.fork (.fork (.tip 654) (.tip 2025))
    (.tip 1323))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3)
    (.tip 1330)) (.fork (.tip 662) (.tip 2032))) (.fork (.fork (.tip 332) (.tip 1681)) (.tip 1006)))
    (.fork (.fork (.fork (.tip 164) (.tip 1506)) (.fork (.tip 840) (.tip 2200))) (.fork (.fork (.tip
    500) (.tip 1858)) (.tip 1175)))) (.fork (.fork (.fork (.fork (.tip 90) (.tip 1416)) (.fork (.tip
    755) (.tip 2115))) (.fork (.fork (.tip 415) (.tip 1770)) (.tip 1093))) (.fork (.fork (.fork
    (.tip 248) (.tip 1597)) (.tip 921)) (.fork (.fork (.tip 576) (.tip 1946)) (.tip 1253))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 49) (.tip 1371)) (.fork (.tip 708) (.tip 2073))) (.fork (.fork
    (.tip 374) (.tip 1723)) (.tip 1053))) (.fork (.fork (.fork (.tip 205) (.tip 1551)) (.tip 880))
    (.fork (.fork (.tip 538) (.tip 1904)) (.tip 1211)))) (.fork (.fork (.fork (.fork (.tip 126)
    (.tip 1459)) (.fork (.tip 798) (.tip 2163))) (.fork (.fork (.tip 460) (.tip 1812)) (.tip 1133)))
    (.fork (.fork (.fork (.tip 289) (.tip 1636)) (.tip 959)) (.fork (.fork (.tip 615) (.tip 1989))
    (.tip 1290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 27) (.tip 1351)) (.fork (.tip
    684) (.tip 2056))) (.fork (.fork (.tip 353) (.tip 1702)) (.tip 1029))) (.fork (.fork (.fork
    (.tip 183) (.tip 1528)) (.fork (.tip 860) (.tip 2218))) (.fork (.fork (.tip 519) (.tip 1880))
    (.tip 1195)))) (.fork (.fork (.fork (.fork (.tip 110) (.tip 1437)) (.fork (.tip 777) (.tip
    2139))) (.fork (.fork (.tip 439) (.tip 1790)) (.tip 1114))) (.fork (.fork (.fork (.tip 271)
    (.tip 1615)) (.tip 940)) (.fork (.fork (.tip 594) (.tip 1966)) (.tip 1270))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 70) (.tip 1392)) (.fork (.tip 732) (.tip 2095))) (.fork (.fork (.tip
    392) (.tip 1746)) (.tip 1075))) (.fork (.fork (.fork (.tip 225) (.tip 1573)) (.tip 901)) (.fork
    (.fork (.tip 558) (.tip 1925)) (.tip 1230)))) (.fork (.fork (.fork (.fork (.tip 145) (.tip
    1483)) (.fork (.tip 818) (.tip 2181))) (.fork (.fork (.tip 481) (.tip 1835)) (.tip 1155)))
    (.fork (.fork (.fork (.tip 311) (.tip 1658)) (.tip 982)) (.fork (.fork (.tip 639) (.tip 2010))
    (.tip 1310))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 1339)) (.fork
    (.tip 673) (.tip 2044))) (.fork (.fork (.tip 342) (.tip 1690)) (.tip 1017))) (.fork (.fork
    (.fork (.tip 172) (.tip 1517)) (.fork (.tip 850) (.tip 2209))) (.fork (.fork (.tip 511) (.tip
    1868)) (.tip 1184)))) (.fork (.fork (.fork (.fork (.tip 101) (.tip 1427)) (.fork (.tip 766)
    (.tip 2127))) (.fork (.fork (.tip 427) (.tip 1780)) (.tip 1103))) (.fork (.fork (.fork (.tip
    259) (.tip 1606)) (.tip 931)) (.fork (.fork (.tip 586) (.tip 1957)) (.tip 1261))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 59) (.tip 1381)) (.fork (.tip 720) (.tip 2084))) (.fork (.fork
    (.tip 384) (.tip 1734)) (.tip 1063))) (.fork (.fork (.fork (.tip 214) (.tip 1562)) (.tip 890))
    (.fork (.fork (.tip 547) (.tip 1914)) (.tip 1221)))) (.fork (.fork (.fork (.fork (.tip 135)
    (.tip 1471)) (.fork (.tip 809) (.tip 2172))) (.fork (.fork (.tip 471) (.tip 1824)) (.tip 1144)))
    (.fork (.fork (.fork (.tip 299) (.tip 1646)) (.tip 971)) (.fork (.fork (.tip 627) (.tip 1999))
    (.tip 1300)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 39) (.tip 1362)) (.fork (.tip
    696) (.tip 2064))) (.fork (.fork (.tip 363) (.tip 1713)) (.tip 1041))) (.fork (.fork (.fork
    (.tip 194) (.tip 1540)) (.fork (.tip 869) (.tip 2228))) (.fork (.fork (.tip 528) (.tip 1892))
    (.tip 1203)))) (.fork (.fork (.fork (.fork (.tip 118) (.tip 1448)) (.fork (.tip 788) (.tip
    2151))) (.fork (.fork (.tip 451) (.tip 1801)) (.tip 1124))) (.fork (.fork (.fork (.tip 280)
    (.tip 1625)) (.tip 949)) (.fork (.fork (.tip 605) (.tip 1977)) (.tip 1281))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 80) (.tip 1404)) (.fork (.tip 744) (.tip 2104))) (.fork (.fork (.tip
    403) (.tip 1758)) (.tip 1083))) (.fork (.fork (.fork (.tip 237) (.tip 1585)) (.tip 911)) (.fork
    (.fork (.tip 568) (.tip 1936)) (.tip 1242)))) (.fork (.fork (.fork (.fork (.tip 154) (.tip
    1495)) (.fork (.tip 829) (.tip 2191))) (.fork (.fork (.tip 490) (.tip 1846)) (.tip 1163)))
    (.fork (.fork (.fork (.tip 321) (.tip 1670)) (.tip 994)) (.fork (.fork (.tip 651) (.tip 2022))
    (.tip 1320)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 9) (.tip 1334))
    (.fork (.tip 667) (.tip 2038))) (.fork (.fork (.tip 337) (.tip 1685)) (.tip 1012))) (.fork
    (.fork (.fork (.tip 168) (.tip 1511)) (.fork (.tip 845) (.tip 2205))) (.fork (.fork (.tip 506)
    (.tip 1864)) (.tip 1180)))) (.fork (.fork (.fork (.fork (.tip 95) (.tip 1422)) (.fork (.tip 760)
    (.tip 2121))) (.fork (.fork (.tip 421) (.tip 1776)) (.tip 1098))) (.fork (.fork (.fork (.tip
    253) (.tip 1601)) (.tip 927)) (.fork (.fork (.tip 580) (.tip 1952)) (.tip 1257))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 55) (.tip 1376)) (.fork (.tip 714) (.tip 2079))) (.fork (.fork
    (.tip 378) (.tip 1728)) (.tip 1058))) (.fork (.fork (.fork (.tip 209) (.tip 1557)) (.tip 885))
    (.fork (.fork (.tip 543) (.tip 1909)) (.tip 1216)))) (.fork (.fork (.fork (.fork (.tip 131)
    (.tip 1465)) (.fork (.tip 804) (.tip 2167))) (.fork (.fork (.tip 465) (.tip 1818)) (.tip 1139)))
    (.fork (.fork (.fork (.tip 294) (.tip 1642)) (.tip 965)) (.fork (.fork (.tip 621) (.tip 1994))
    (.tip 1294)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 33) (.tip 1357)) (.fork (.tip
    690) (.tip 2060))) (.fork (.fork (.tip 358) (.tip 1708)) (.tip 1035))) (.fork (.fork (.fork
    (.tip 189) (.tip 1534)) (.fork (.tip 864) (.tip 2223))) (.fork (.fork (.tip 524) (.tip 1886))
    (.tip 1199)))) (.fork (.fork (.fork (.fork (.tip 114) (.tip 1442)) (.fork (.tip 783) (.tip
    2145))) (.fork (.fork (.tip 445) (.tip 1795)) (.tip 1119))) (.fork (.fork (.fork (.tip 276)
    (.tip 1620)) (.tip 945)) (.fork (.fork (.tip 600) (.tip 1971)) (.tip 1275))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 76) (.tip 1398)) (.fork (.tip 738) (.tip 2099))) (.fork (.fork (.tip
    397) (.tip 1752)) (.tip 1079))) (.fork (.fork (.fork (.tip 231) (.tip 1579)) (.tip 906)) (.fork
    (.fork (.tip 563) (.tip 1930)) (.tip 1236)))) (.fork (.fork (.fork (.fork (.tip 149) (.tip
    1489)) (.fork (.tip 823) (.tip 2185))) (.fork (.fork (.tip 485) (.tip 1840)) (.tip 1159)))
    (.fork (.fork (.fork (.tip 316) (.tip 1664)) (.tip 988)) (.fork (.fork (.tip 645) (.tip 2016))
    (.tip 1316))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 1345)) (.fork
    (.tip 678) (.tip 2050))) (.fork (.fork (.tip 348) (.tip 1696)) (.tip 1023))) (.fork (.fork
    (.fork (.tip 177) (.tip 1522)) (.fork (.tip 855) (.tip 2213))) (.fork (.fork (.tip 515) (.tip
    1874)) (.tip 1189)))) (.fork (.fork (.fork (.fork (.tip 106) (.tip 1432)) (.fork (.tip 771)
    (.tip 2133))) (.fork (.fork (.tip 433) (.tip 1786)) (.tip 1109))) (.fork (.fork (.fork (.tip
    265) (.tip 1611)) (.tip 935)) (.fork (.fork (.tip 590) (.tip 1962)) (.tip 1266))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 64) (.tip 1386)) (.fork (.tip 726) (.tip 2089))) (.fork (.fork
    (.tip 388) (.tip 1740)) (.tip 1069))) (.fork (.fork (.fork (.tip 219) (.tip 1567)) (.tip 896))
    (.fork (.fork (.tip 552) (.tip 1920)) (.tip 1225)))) (.fork (.fork (.fork (.fork (.tip 141)
    (.tip 1477)) (.fork (.tip 813) (.tip 2177))) (.fork (.fork (.tip 477) (.tip 1830)) (.tip 1149)))
    (.fork (.fork (.fork (.tip 305) (.tip 1652)) (.tip 977)) (.fork (.fork (.tip 633) (.tip 2005))
    (.tip 1304)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 44) (.tip 1367)) (.fork (.tip
    702) (.tip 2068))) (.fork (.fork (.tip 369) (.tip 1718)) (.tip 1047))) (.fork (.fork (.fork
    (.tip 199) (.tip 1546)) (.tip 875)) (.fork (.fork (.tip 532) (.tip 1898)) (.tip 1207)))) (.fork
    (.fork (.fork (.fork (.tip 122) (.tip 1454)) (.fork (.tip 792) (.tip 2157))) (.fork (.fork (.tip
    455) (.tip 1807)) (.tip 1128))) (.fork (.fork (.fork (.tip 284) (.tip 1631)) (.tip 953)) (.fork
    (.fork (.tip 610) (.tip 1983)) (.tip 1286))))) (.fork (.fork (.fork (.fork (.fork (.tip 84)
    (.tip 1410)) (.fork (.tip 750) (.tip 2109))) (.fork (.fork (.tip 409) (.tip 1764)) (.tip 1087)))
    (.fork (.fork (.fork (.tip 243) (.tip 1591)) (.tip 916)) (.fork (.fork (.tip 572) (.tip 1941))
    (.tip 1247)))) (.fork (.fork (.fork (.fork (.tip 159) (.tip 1501)) (.fork (.tip 834) (.tip
    2195))) (.fork (.fork (.tip 495) (.tip 1852)) (.tip 1169))) (.fork (.fork (.fork (.tip 327)
    (.tip 1676)) (.tip 1000)) (.fork (.fork (.tip 657) (.tip 2027)) (.tip 1326)))))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2) (.tip 1329)) (.fork
    (.tip 660) (.tip 2031))) (.fork (.fork (.tip 330) (.tip 1679)) (.tip 1005))) (.fork (.fork
    (.fork (.tip 162) (.tip 1505)) (.fork (.tip 838) (.tip 2199))) (.fork (.fork (.tip 499) (.tip
    1857)) (.tip 1173)))) (.fork (.fork (.fork (.fork (.tip 88) (.tip 1414)) (.fork (.tip 753) (.tip
    2113))) (.fork (.fork (.tip 414) (.tip 1769)) (.tip 1091))) (.fork (.fork (.fork (.tip 247)
    (.tip 1595)) (.tip 920)) (.fork (.fork (.tip 575) (.tip 1945)) (.tip 1252))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 48) (.tip 1370)) (.fork (.tip 707) (.tip 2072))) (.fork (.fork (.tip
    373) (.tip 1722)) (.tip 1052))) (.fork (.fork (.fork (.tip 203) (.tip 1550)) (.tip 878)) (.fork
    (.fork (.tip 537) (.tip 1902)) (.tip 1210)))) (.fork (.fork (.fork (.fork (.tip 125) (.tip
    1458)) (.fork (.tip 796) (.tip 2161))) (.fork (.fork (.tip 458) (.tip 1810)) (.tip 1132)))
    (.fork (.fork (.fork (.tip 287) (.tip 1635)) (.tip 957)) (.fork (.fork (.tip 614) (.tip 1987))
    (.tip 1289)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 25) (.tip 1350)) (.fork (.tip
    682) (.tip 2055))) (.fork (.fork (.tip 351) (.tip 1701)) (.tip 1027))) (.fork (.fork (.fork
    (.tip 181) (.tip 1526)) (.fork (.tip 859) (.tip 2217))) (.fork (.fork (.tip 518) (.tip 1878))
    (.tip 1194)))) (.fork (.fork (.fork (.fork (.tip 109) (.tip 1435)) (.fork (.tip 775) (.tip
    2137))) (.fork (.fork (.tip 437) (.tip 1789)) (.tip 1112))) (.fork (.fork (.fork (.tip 269)
    (.tip 1614)) (.tip 939)) (.fork (.fork (.tip 593) (.tip 1965)) (.tip 1269))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 68) (.tip 1391)) (.fork (.tip 730) (.tip 2094))) (.fork (.fork (.tip
    391) (.tip 1745)) (.tip 1073))) (.fork (.fork (.fork (.tip 224) (.tip 1571)) (.tip 899)) (.fork
    (.fork (.tip 556) (.tip 1923)) (.tip 1229)))) (.fork (.fork (.fork (.fork (.tip 144) (.tip
    1481)) (.fork (.tip 816) (.tip 2180))) (.fork (.fork (.tip 480) (.tip 1834)) (.tip 1154)))
    (.fork (.fork (.fork (.tip 309) (.tip 1656)) (.tip 981)) (.fork (.fork (.tip 637) (.tip 2009))
    (.tip 1308))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 14) (.tip 1337)) (.fork
    (.tip 672) (.tip 2043))) (.fork (.fork (.tip 340) (.tip 1689)) (.tip 1015))) (.fork (.fork
    (.fork (.tip 171) (.tip 1516)) (.fork (.tip 849) (.tip 2208))) (.fork (.fork (.tip 510) (.tip
    1867)) (.tip 1183)))) (.fork (.fork (.fork (.fork (.tip 99) (.tip 1426)) (.fork (.tip 765) (.tip
    2126))) (.fork (.fork (.tip 426) (.tip 1779)) (.tip 1102))) (.fork (.fork (.fork (.tip 258)
    (.tip 1605)) (.tip 930)) (.fork (.fork (.tip 585) (.tip 1956)) (.tip 1260))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 58) (.tip 1380)) (.fork (.tip 719) (.tip 2082))) (.fork (.fork (.tip
    382) (.tip 1733)) (.tip 1062))) (.fork (.fork (.fork (.tip 213) (.tip 1560)) (.tip 889)) (.fork
    (.fork (.tip 546) (.tip 1913)) (.tip 1219)))) (.fork (.fork (.fork (.fork (.tip 134) (.tip
    1469)) (.fork (.tip 808) (.tip 2170))) (.fork (.fork (.tip 470) (.tip 1823)) (.tip 1142)))
    (.fork (.fork (.fork (.tip 297) (.tip 1645)) (.tip 969)) (.fork (.fork (.tip 626) (.tip 1997))
    (.tip 1299)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 37) (.tip 1360)) (.fork (.tip
    695) (.tip 2063))) (.fork (.fork (.tip 362) (.tip 1712)) (.tip 1039))) (.fork (.fork (.fork
    (.tip 193) (.tip 1538)) (.fork (.tip 867) (.tip 2227))) (.fork (.fork (.tip 527) (.tip 1891))
    (.tip 1202)))) (.fork (.fork (.fork (.fork (.tip 117) (.tip 1447)) (.fork (.tip 787) (.tip
    2150))) (.fork (.fork (.tip 450) (.tip 1799)) (.tip 1123))) (.fork (.fork (.fork (.tip 279)
    (.tip 1624)) (.tip 948)) (.fork (.fork (.tip 603) (.tip 1975)) (.tip 1280))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 79) (.tip 1402)) (.fork (.tip 743) (.tip 2103))) (.fork (.fork (.tip
    402) (.tip 1756)) (.tip 1082))) (.fork (.fork (.fork (.tip 236) (.tip 1584)) (.tip 909)) (.fork
    (.fork (.tip 566) (.tip 1934)) (.tip 1241)))) (.fork (.fork (.fork (.fork (.tip 152) (.tip
    1493)) (.fork (.tip 827) (.tip 2189))) (.fork (.fork (.tip 488) (.tip 1845)) (.tip 1162)))
    (.fork (.fork (.fork (.tip 319) (.tip 1668)) (.tip 992)) (.fork (.fork (.tip 650) (.tip 2021))
    (.tip 1319)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 7) (.tip 1333))
    (.fork (.tip 665) (.tip 2037))) (.fork (.fork (.tip 335) (.tip 1684)) (.tip 1010))) (.fork
    (.fork (.fork (.tip 167) (.tip 1510)) (.fork (.tip 844) (.tip 2204))) (.fork (.fork (.tip 504)
    (.tip 1862)) (.tip 1179)))) (.fork (.fork (.fork (.fork (.tip 94) (.tip 1421)) (.fork (.tip 759)
    (.tip 2120))) (.fork (.fork (.tip 420) (.tip 1774)) (.tip 1096))) (.fork (.fork (.fork (.tip
    251) (.tip 1600)) (.tip 925)) (.fork (.fork (.tip 579) (.tip 1950)) (.tip 1256))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 54) (.tip 1375)) (.fork (.tip 713) (.tip 2077))) (.fork (.fork
    (.tip 377) (.tip 1727)) (.tip 1057))) (.fork (.fork (.fork (.tip 208) (.tip 1555)) (.tip 883))
    (.fork (.fork (.tip 542) (.tip 1907)) (.tip 1214)))) (.fork (.fork (.fork (.fork (.tip 129)
    (.tip 1464)) (.fork (.tip 802) (.tip 2166))) (.fork (.fork (.tip 464) (.tip 1817)) (.tip 1137)))
    (.fork (.fork (.fork (.tip 293) (.tip 1641)) (.tip 963)) (.fork (.fork (.tip 620) (.tip 1992))
    (.tip 1293)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 31) (.tip 1355)) (.fork (.tip
    689) (.tip 2059))) (.fork (.fork (.tip 356) (.tip 1707)) (.tip 1034))) (.fork (.fork (.fork
    (.tip 187) (.tip 1533)) (.fork (.tip 863) (.tip 2222))) (.fork (.fork (.tip 523) (.tip 1884))
    (.tip 1198)))) (.fork (.fork (.fork (.fork (.tip 113) (.tip 1441)) (.fork (.tip 781) (.tip
    2144))) (.fork (.fork (.tip 443) (.tip 1794)) (.tip 1118))) (.fork (.fork (.fork (.tip 274)
    (.tip 1619)) (.tip 944)) (.fork (.fork (.tip 598) (.tip 1969)) (.tip 1274))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 74) (.tip 1397)) (.fork (.tip 736) (.tip 2098))) (.fork (.fork (.tip
    396) (.tip 1751)) (.tip 1078))) (.fork (.fork (.fork (.tip 230) (.tip 1577)) (.tip 904)) (.fork
    (.fork (.tip 561) (.tip 1929)) (.tip 1235)))) (.fork (.fork (.fork (.fork (.tip 148) (.tip
    1487)) (.fork (.tip 821) (.tip 2184))) (.fork (.fork (.tip 484) (.tip 1839)) (.tip 1158)))
    (.fork (.fork (.fork (.tip 314) (.tip 1662)) (.tip 986)) (.fork (.fork (.tip 643) (.tip 2014))
    (.tip 1315))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 20) (.tip 1343)) (.fork
    (.tip 676) (.tip 2049))) (.fork (.fork (.tip 346) (.tip 1695)) (.tip 1021))) (.fork (.fork
    (.fork (.tip 176) (.tip 1521)) (.fork (.tip 854) (.tip 2212))) (.fork (.fork (.tip 514) (.tip
    1872)) (.tip 1188)))) (.fork (.fork (.fork (.fork (.tip 105) (.tip 1430)) (.fork (.tip 770)
    (.tip 2131))) (.fork (.fork (.tip 432) (.tip 1784)) (.tip 1107))) (.fork (.fork (.fork (.tip
    264) (.tip 1610)) (.tip 934)) (.fork (.fork (.tip 589) (.tip 1961)) (.tip 1265))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 63) (.tip 1384)) (.fork (.tip 725) (.tip 2087))) (.fork (.fork
    (.tip 387) (.tip 1739)) (.tip 1068))) (.fork (.fork (.fork (.tip 217) (.tip 1566)) (.tip 894))
    (.fork (.fork (.tip 551) (.tip 1919)) (.tip 1224)))) (.fork (.fork (.fork (.fork (.tip 140)
    (.tip 1475)) (.fork (.tip 812) (.tip 2175))) (.fork (.fork (.tip 475) (.tip 1829)) (.tip 1148)))
    (.fork (.fork (.fork (.tip 303) (.tip 1651)) (.tip 975)) (.fork (.fork (.tip 632) (.tip 2003))
    (.tip 1303)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 42) (.tip 1366)) (.fork (.tip
    700) (.tip 2067))) (.fork (.fork (.tip 368) (.tip 1717)) (.tip 1045))) (.fork (.fork (.fork
    (.tip 198) (.tip 1545)) (.tip 873)) (.fork (.fork (.tip 531) (.tip 1897)) (.tip 1206)))) (.fork
    (.fork (.fork (.fork (.tip 121) (.tip 1452)) (.fork (.tip 791) (.tip 2155))) (.fork (.fork (.tip
    454) (.tip 1805)) (.tip 1127))) (.fork (.fork (.fork (.tip 283) (.tip 1630)) (.tip 952)) (.fork
    (.fork (.tip 608) (.tip 1981)) (.tip 1285))))) (.fork (.fork (.fork (.fork (.fork (.tip 83)
    (.tip 1408)) (.fork (.tip 748) (.tip 2108))) (.fork (.fork (.tip 407) (.tip 1763)) (.tip 1086)))
    (.fork (.fork (.fork (.tip 242) (.tip 1590)) (.tip 914)) (.fork (.fork (.tip 571) (.tip 1940))
    (.tip 1246)))) (.fork (.fork (.fork (.fork (.tip 157) (.tip 1500)) (.fork (.tip 832) (.tip
    2194))) (.fork (.fork (.tip 493) (.tip 1851)) (.tip 1167))) (.fork (.fork (.fork (.tip 325)
    (.tip 1674)) (.tip 999)) (.fork (.fork (.tip 655) (.tip 2026)) (.tip 1324))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 5) (.tip 1331)) (.fork (.tip 663) (.tip
    2034))) (.fork (.fork (.tip 333) (.tip 1682)) (.tip 1008))) (.fork (.fork (.fork (.tip 165)
    (.tip 1507)) (.fork (.tip 841) (.tip 2201))) (.fork (.fork (.tip 502) (.tip 1860)) (.tip
    1177)))) (.fork (.fork (.fork (.fork (.tip 91) (.tip 1417)) (.fork (.tip 756) (.tip 2116)))
    (.fork (.fork (.tip 417) (.tip 1771)) (.tip 1094))) (.fork (.fork (.fork (.tip 249) (.tip 1598))
    (.tip 923)) (.fork (.fork (.tip 577) (.tip 1947)) (.tip 1254))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 51) (.tip 1372)) (.fork (.tip 710) (.tip 2075))) (.fork (.fork (.tip 375) (.tip
    1724)) (.tip 1054))) (.fork (.fork (.fork (.tip 206) (.tip 1552)) (.tip 881)) (.fork (.fork
    (.tip 540) (.tip 1905)) (.tip 1212)))) (.fork (.fork (.fork (.fork (.tip 127) (.tip 1461))
    (.fork (.tip 799) (.tip 2164))) (.fork (.fork (.tip 461) (.tip 1814)) (.tip 1135))) (.fork
    (.fork (.fork (.tip 290) (.tip 1638)) (.tip 960)) (.fork (.fork (.tip 617) (.tip 1990)) (.tip
    1291)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 28) (.tip 1353)) (.fork (.tip 686)
    (.tip 2057))) (.fork (.fork (.tip 354) (.tip 1704)) (.tip 1030))) (.fork (.fork (.fork (.tip
    184) (.tip 1530)) (.fork (.tip 861) (.tip 2219))) (.fork (.fork (.tip 520) (.tip 1882)) (.tip
    1196)))) (.fork (.fork (.fork (.fork (.tip 111) (.tip 1438)) (.fork (.tip 778) (.tip 2141)))
    (.fork (.fork (.tip 440) (.tip 1791)) (.tip 1115))) (.fork (.fork (.fork (.tip 272) (.tip 1616))
    (.tip 941)) (.fork (.fork (.tip 596) (.tip 1967)) (.tip 1271))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 71) (.tip 1394)) (.fork (.tip 733) (.tip 2096))) (.fork (.fork (.tip 393) (.tip
    1748)) (.tip 1076))) (.fork (.fork (.fork (.tip 226) (.tip 1575)) (.tip 902)) (.fork (.fork
    (.tip 559) (.tip 1926)) (.tip 1231)))) (.fork (.fork (.fork (.fork (.tip 146) (.tip 1485))
    (.fork (.tip 819) (.tip 2182))) (.fork (.fork (.tip 482) (.tip 1836)) (.tip 1156))) (.fork
    (.fork (.fork (.tip 312) (.tip 1659)) (.tip 984)) (.fork (.fork (.tip 641) (.tip 2011)) (.tip
    1311))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 17) (.tip 1341)) (.fork (.tip
    674) (.tip 2046))) (.fork (.fork (.tip 343) (.tip 1692)) (.tip 1018))) (.fork (.fork (.fork
    (.tip 173) (.tip 1518)) (.fork (.tip 851) (.tip 2210))) (.fork (.fork (.tip 512) (.tip 1870))
    (.tip 1185)))) (.fork (.fork (.fork (.fork (.tip 103) (.tip 1428)) (.fork (.tip 767) (.tip
    2129))) (.fork (.fork (.tip 429) (.tip 1781)) (.tip 1105))) (.fork (.fork (.fork (.tip 261)
    (.tip 1607)) (.tip 932)) (.fork (.fork (.tip 587) (.tip 1958)) (.tip 1262))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 60) (.tip 1382)) (.fork (.tip 722) (.tip 2085))) (.fork (.fork (.tip
    385) (.tip 1736)) (.tip 1065))) (.fork (.fork (.fork (.tip 215) (.tip 1563)) (.tip 891)) (.fork
    (.fork (.tip 548) (.tip 1916)) (.tip 1222)))) (.fork (.fork (.fork (.fork (.tip 137) (.tip
    1473)) (.fork (.tip 810) (.tip 2173))) (.fork (.fork (.tip 473) (.tip 1826)) (.tip 1145)))
    (.fork (.fork (.fork (.tip 300) (.tip 1648)) (.tip 972)) (.fork (.fork (.tip 629) (.tip 2000))
    (.tip 1301)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 40) (.tip 1363)) (.fork (.tip
    697) (.tip 2065))) (.fork (.fork (.tip 364) (.tip 1714)) (.tip 1042))) (.fork (.fork (.fork
    (.tip 195) (.tip 1542)) (.fork (.tip 870) (.tip 2229))) (.fork (.fork (.tip 529) (.tip 1893))
    (.tip 1204)))) (.fork (.fork (.fork (.fork (.tip 119) (.tip 1450)) (.fork (.tip 789) (.tip
    2153))) (.fork (.fork (.tip 452) (.tip 1803)) (.tip 1125))) (.fork (.fork (.fork (.tip 281)
    (.tip 1626)) (.tip 950)) (.fork (.fork (.tip 606) (.tip 1978)) (.tip 1283))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 81) (.tip 1406)) (.fork (.tip 745) (.tip 2105))) (.fork (.fork (.tip
    405) (.tip 1760)) (.tip 1084))) (.fork (.fork (.fork (.tip 238) (.tip 1587)) (.tip 912)) (.fork
    (.fork (.tip 569) (.tip 1937)) (.tip 1243)))) (.fork (.fork (.fork (.fork (.tip 155) (.tip
    1496)) (.fork (.tip 830) (.tip 2192))) (.fork (.fork (.tip 491) (.tip 1848)) (.tip 1164)))
    (.fork (.fork (.fork (.tip 322) (.tip 1672)) (.tip 996)) (.fork (.fork (.tip 653) (.tip 2023))
    (.tip 1321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 11) (.tip
    1335)) (.fork (.tip 669) (.tip 2040))) (.fork (.fork (.tip 338) (.tip 1686)) (.tip 1013)))
    (.fork (.fork (.fork (.tip 169) (.tip 1513)) (.fork (.tip 846) (.tip 2206))) (.fork (.fork (.tip
    507) (.tip 1865)) (.tip 1181)))) (.fork (.fork (.fork (.fork (.tip 96) (.tip 1424)) (.fork (.tip
    761) (.tip 2122))) (.fork (.fork (.tip 423) (.tip 1777)) (.tip 1099))) (.fork (.fork (.fork
    (.tip 255) (.tip 1602)) (.tip 928)) (.fork (.fork (.tip 582) (.tip 1953)) (.tip 1258))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 56) (.tip 1377)) (.fork (.tip 716) (.tip 2080))) (.fork (.fork
    (.tip 380) (.tip 1730)) (.tip 1059))) (.fork (.fork (.fork (.tip 210) (.tip 1558)) (.tip 886))
    (.fork (.fork (.tip 544) (.tip 1910)) (.tip 1217)))) (.fork (.fork (.fork (.fork (.tip 132)
    (.tip 1467)) (.fork (.tip 806) (.tip 2168))) (.fork (.fork (.tip 467) (.tip 1819)) (.tip 1140)))
    (.fork (.fork (.fork (.tip 295) (.tip 1643)) (.tip 966)) (.fork (.fork (.tip 623) (.tip 1995))
    (.tip 1296)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 34) (.tip 1358)) (.fork (.tip
    692) (.tip 2061))) (.fork (.fork (.tip 359) (.tip 1710)) (.tip 1036))) (.fork (.fork (.fork
    (.tip 190) (.tip 1535)) (.fork (.tip 865) (.tip 2224))) (.fork (.fork (.tip 525) (.tip 1888))
    (.tip 1200)))) (.fork (.fork (.fork (.fork (.tip 115) (.tip 1444)) (.fork (.tip 785) (.tip
    2147))) (.fork (.fork (.tip 447) (.tip 1796)) (.tip 1121))) (.fork (.fork (.fork (.tip 277)
    (.tip 1621)) (.tip 946)) (.fork (.fork (.tip 601) (.tip 1972)) (.tip 1277))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 77) (.tip 1400)) (.fork (.tip 740) (.tip 2100))) (.fork (.fork (.tip
    399) (.tip 1754)) (.tip 1080))) (.fork (.fork (.fork (.tip 233) (.tip 1581)) (.tip 907)) (.fork
    (.fork (.tip 564) (.tip 1931)) (.tip 1238)))) (.fork (.fork (.fork (.fork (.tip 150) (.tip
    1491)) (.fork (.tip 825) (.tip 2186))) (.fork (.fork (.tip 486) (.tip 1842)) (.tip 1160)))
    (.fork (.fork (.fork (.tip 317) (.tip 1666)) (.tip 989)) (.fork (.fork (.tip 646) (.tip 2018))
    (.tip 1317))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 23) (.tip 1347)) (.fork
    (.tip 679) (.tip 2052))) (.fork (.fork (.tip 349) (.tip 1698)) (.tip 1025))) (.fork (.fork
    (.fork (.tip 179) (.tip 1523)) (.fork (.tip 856) (.tip 2214))) (.fork (.fork (.tip 516) (.tip
    1875)) (.tip 1191)))) (.fork (.fork (.fork (.fork (.tip 107) (.tip 1433)) (.fork (.tip 772)
    (.tip 2135))) (.fork (.fork (.tip 434) (.tip 1787)) (.tip 1110))) (.fork (.fork (.fork (.tip
    267) (.tip 1612)) (.tip 936)) (.fork (.fork (.tip 591) (.tip 1963)) (.tip 1267))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 65) (.tip 1387)) (.fork (.tip 727) (.tip 2090))) (.fork (.fork
    (.tip 389) (.tip 1742)) (.tip 1070))) (.fork (.fork (.fork (.tip 221) (.tip 1569)) (.tip 897))
    (.fork (.fork (.tip 553) (.tip 1921)) (.tip 1226)))) (.fork (.fork (.fork (.fork (.tip 142)
    (.tip 1479)) (.fork (.tip 814) (.tip 2178))) (.fork (.fork (.tip 478) (.tip 1831)) (.tip 1151)))
    (.fork (.fork (.fork (.tip 306) (.tip 1654)) (.tip 978)) (.fork (.fork (.tip 634) (.tip 2006))
    (.tip 1305)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 45) (.tip 1368)) (.fork (.tip
    703) (.tip 2069))) (.fork (.fork (.tip 370) (.tip 1720)) (.tip 1048))) (.fork (.fork (.fork
    (.tip 200) (.tip 1547)) (.tip 876)) (.fork (.fork (.tip 534) (.tip 1899)) (.tip 1208)))) (.fork
    (.fork (.fork (.fork (.tip 123) (.tip 1455)) (.fork (.tip 793) (.tip 2158))) (.fork (.fork (.tip
    456) (.tip 1808)) (.tip 1129))) (.fork (.fork (.fork (.tip 285) (.tip 1632)) (.tip 954)) (.fork
    (.fork (.tip 611) (.tip 1984)) (.tip 1287))))) (.fork (.fork (.fork (.fork (.fork (.tip 85)
    (.tip 1412)) (.fork (.tip 751) (.tip 2110))) (.fork (.fork (.tip 410) (.tip 1766)) (.tip 1089)))
    (.fork (.fork (.fork (.tip 245) (.tip 1593)) (.tip 917)) (.fork (.fork (.tip 573) (.tip 1942))
    (.tip 1248)))) (.fork (.fork (.fork (.fork (.tip 160) (.tip 1502)) (.fork (.tip 835) (.tip
    2196))) (.fork (.fork (.tip 496) (.tip 1854)) (.tip 1170))) (.fork (.fork (.fork (.tip 328)
    (.tip 1677)) (.tip 1002)) (.fork (.fork (.tip 658) (.tip 2028)) (.tip 1327))))))))))) r
  origin σ := readOrigin (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 0) (.tip 24769)) (.tip 12513)) (.fork (.tip 6320) (.tip 18801)))
    (.fork (.fork (.tip 3200) (.tip 15760)) (.fork (.tip 9408) (.tip 21824)))) (.fork (.fork (.fork
    (.fork (.tip 1600) (.tip 26321)) (.tip 14080)) (.fork (.tip 7969) (.tip 20320))) (.fork (.fork
    (.tip 4768) (.tip 17360)) (.fork (.tip 10976) (.tip 23264))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 736) (.tip 25600)) (.tip 13281)) (.fork (.tip 7200) (.tip 19536))) (.fork (.fork
    (.tip 3985) (.tip 16593)) (.fork (.tip 10192) (.tip 22529)))) (.fork (.fork (.fork (.tip 2432)
    (.tip 14944)) (.fork (.tip 8689) (.tip 21088))) (.fork (.fork (.tip 5504) (.tip 18081)) (.fork
    (.tip 11824) (.tip 24048)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 337) (.tip
    25200)) (.tip 12864)) (.fork (.tip 6768) (.tip 19169))) (.fork (.fork (.tip 3601) (.tip 16177))
    (.fork (.tip 9777) (.tip 22176)))) (.fork (.fork (.fork (.fork (.tip 2032) (.tip 26768)) (.tip
    14496)) (.fork (.tip 8336) (.tip 20704))) (.fork (.fork (.tip 5153) (.tip 17729)) (.fork (.tip
    11376) (.tip 23648))))) (.fork (.fork (.fork (.fork (.fork (.tip 1136) (.tip 25936)) (.tip
    13665)) (.fork (.tip 7632) (.tip 19952))) (.fork (.fork (.tip 4369) (.tip 16992)) (.fork (.tip
    10592) (.tip 22896)))) (.fork (.fork (.fork (.tip 2832) (.tip 15344)) (.fork (.tip 9040) (.tip
    21424))) (.fork (.fork (.tip 5904) (.tip 18432)) (.fork (.tip 12176) (.tip 24416))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 161) (.tip 24992)) (.tip 12689)) (.fork (.tip
    6560) (.tip 18992))) (.fork (.fork (.tip 3376) (.tip 15984)) (.fork (.tip 9569) (.tip 22000))))
    (.fork (.fork (.fork (.fork (.tip 1808) (.tip 26544)) (.tip 14289)) (.fork (.tip 8145) (.tip
    20497))) (.fork (.fork (.tip 4992) (.tip 17520)) (.fork (.tip 11184) (.tip 23456))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 928) (.tip 25761)) (.tip 13473)) (.fork (.tip 7424) (.tip
    19760))) (.fork (.fork (.tip 4177) (.tip 16784)) (.fork (.tip 10368) (.tip 22736)))) (.fork
    (.fork (.fork (.tip 2640) (.tip 15153)) (.fork (.tip 8864) (.tip 21249))) (.fork (.fork (.tip
    5712) (.tip 18257)) (.fork (.tip 11985) (.tip 24240)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 528) (.tip 25392)) (.tip 13056)) (.fork (.tip 6976) (.tip 19344))) (.fork (.fork
    (.tip 3793) (.tip 16384)) (.fork (.tip 10000) (.tip 22368)))) (.fork (.fork (.fork (.fork (.tip
    2256) (.tip 26992)) (.tip 14704)) (.fork (.tip 8513) (.tip 20880))) (.fork (.fork (.tip 5328)
    (.tip 17905)) (.fork (.tip 11600) (.tip 23872))))) (.fork (.fork (.fork (.fork (.fork (.tip
    1344) (.tip 26112)) (.tip 13888)) (.fork (.tip 7808) (.tip 20144))) (.fork (.fork (.tip 4560)
    (.tip 17184)) (.fork (.tip 10784) (.tip 23072)))) (.fork (.fork (.fork (.tip 3008) (.tip 15552))
    (.fork (.tip 9216) (.tip 21600))) (.fork (.fork (.tip 6128) (.tip 18624)) (.fork (.tip 12336)
    (.tip 24608)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 81) (.tip
    24864)) (.tip 12608)) (.fork (.tip 6448) (.tip 18881))) (.fork (.fork (.tip 3280) (.tip 15872))
    (.fork (.tip 9489) (.tip 21905)))) (.fork (.fork (.fork (.fork (.tip 1697) (.tip 26448)) (.tip
    14192)) (.fork (.tip 8064) (.tip 20400))) (.fork (.fork (.tip 4896) (.tip 17440)) (.fork (.tip
    11088) (.tip 23360))))) (.fork (.fork (.fork (.fork (.fork (.tip 817) (.tip 25680)) (.tip
    13392)) (.fork (.tip 7297) (.tip 19633))) (.fork (.fork (.tip 4080) (.tip 16673)) (.fork (.tip
    10272) (.tip 22624)))) (.fork (.fork (.fork (.tip 2544) (.tip 15056)) (.fork (.tip 8769) (.tip
    21168))) (.fork (.fork (.tip 5616) (.tip 18176)) (.fork (.tip 11904) (.tip 24144)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 432) (.tip 25297)) (.tip 12961)) (.fork (.tip 6880)
    (.tip 19264))) (.fork (.fork (.tip 3712) (.tip 16288)) (.fork (.tip 9872) (.tip 22257)))) (.fork
    (.fork (.fork (.fork (.tip 2144) (.tip 26880)) (.tip 14592)) (.fork (.tip 8433) (.tip 20784)))
    (.fork (.fork (.tip 5248) (.tip 17824)) (.fork (.tip 11504) (.tip 23744))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 1216) (.tip 26017)) (.tip 13792)) (.fork (.tip 7713) (.tip 20033)))
    (.fork (.fork (.tip 4465) (.tip 17104)) (.fork (.tip 10688) (.tip 22977)))) (.fork (.fork (.fork
    (.tip 2913) (.tip 15440)) (.fork (.tip 9120) (.tip 21505))) (.fork (.fork (.tip 6032) (.tip
    18529)) (.fork (.tip 12256) (.tip 24497))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 256) (.tip 25104)) (.tip 12784)) (.fork (.tip 6657) (.tip 19088))) (.fork (.fork (.tip
    3488) (.tip 16096)) (.fork (.tip 9696) (.tip 22081)))) (.fork (.fork (.fork (.fork (.tip 1936)
    (.tip 26656)) (.tip 14369)) (.fork (.tip 8256) (.tip 20609))) (.fork (.fork (.tip 5073) (.tip
    17632)) (.fork (.tip 11280) (.tip 23552))))) (.fork (.fork (.fork (.fork (.fork (.tip 1040)
    (.tip 25856)) (.tip 13584)) (.fork (.tip 7520) (.tip 19856))) (.fork (.fork (.tip 4273) (.tip
    16880)) (.fork (.tip 10480) (.tip 22816)))) (.fork (.fork (.fork (.tip 2752) (.tip 15233))
    (.fork (.tip 8945) (.tip 21344))) (.fork (.fork (.tip 5793) (.tip 18352)) (.fork (.tip 12080)
    (.tip 24321)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 624) (.tip 25504)) (.tip
    13168)) (.fork (.tip 7072) (.tip 19425))) (.fork (.fork (.tip 3888) (.tip 16512)) (.fork (.tip
    10081) (.tip 22448)))) (.fork (.fork (.fork (.tip 2352) (.tip 14832)) (.fork (.tip 8608) (.tip
    20976))) (.fork (.fork (.tip 5424) (.tip 18000)) (.fork (.tip 11728) (.tip 23953))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 1472) (.tip 26224)) (.tip 13984)) (.fork (.tip 7888) (.tip
    20240))) (.fork (.fork (.tip 4672) (.tip 17264)) (.fork (.tip 10881) (.tip 23168)))) (.fork
    (.fork (.fork (.tip 3104) (.tip 15680)) (.fork (.tip 9312) (.tip 21712))) (.fork (.fork (.tip
    6224) (.tip 18720)) (.fork (.tip 12433) (.tip 24688))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 33) (.tip 24816)) (.tip 12561)) (.fork (.tip 6384) (.tip
    18848))) (.fork (.fork (.tip 3233) (.tip 15808)) (.fork (.tip 9456) (.tip 21872)))) (.fork
    (.fork (.fork (.fork (.tip 1648) (.tip 26384)) (.tip 14128)) (.fork (.tip 8017) (.tip 20368)))
    (.fork (.fork (.tip 4832) (.tip 17392)) (.fork (.tip 11025) (.tip 23313))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 784) (.tip 25648)) (.tip 13329)) (.fork (.tip 7264) (.tip 19584)))
    (.fork (.fork (.tip 4032) (.tip 16640)) (.fork (.tip 10225) (.tip 22576)))) (.fork (.fork (.fork
    (.tip 2481) (.tip 14993)) (.fork (.tip 8736) (.tip 21121))) (.fork (.fork (.tip 5552) (.tip
    18129)) (.fork (.tip 11857) (.tip 24081)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    384) (.tip 25248)) (.tip 12913)) (.fork (.tip 6832) (.tip 19217))) (.fork (.fork (.tip 3648)
    (.tip 16224)) (.fork (.tip 9824) (.tip 22209)))) (.fork (.fork (.fork (.fork (.tip 2080) (.tip
    26832)) (.tip 14544)) (.fork (.tip 8400) (.tip 20737))) (.fork (.fork (.tip 5200) (.tip 17776))
    (.fork (.tip 11440) (.tip 23696))))) (.fork (.fork (.fork (.fork (.fork (.tip 1169) (.tip
    25984)) (.tip 13728)) (.fork (.tip 7680) (.tip 20000))) (.fork (.fork (.tip 4432) (.tip 17040))
    (.fork (.tip 10641) (.tip 22944)))) (.fork (.fork (.fork (.tip 2880) (.tip 15376)) (.fork (.tip
    9072) (.tip 21472))) (.fork (.fork (.tip 5968) (.tip 18481)) (.fork (.tip 12208) (.tip
    24449))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 208) (.tip 25056)) (.tip
    12736)) (.fork (.tip 6624) (.tip 19025))) (.fork (.fork (.tip 3424) (.tip 16032)) (.fork (.tip
    9632) (.tip 22048)))) (.fork (.fork (.fork (.fork (.tip 1872) (.tip 26608)) (.tip 14336)) (.fork
    (.tip 8208) (.tip 20560))) (.fork (.fork (.tip 5025) (.tip 17584)) (.fork (.tip 11232) (.tip
    23504))))) (.fork (.fork (.fork (.fork (.fork (.tip 992) (.tip 25809)) (.tip 13521)) (.fork
    (.tip 7472) (.tip 19808))) (.fork (.fork (.tip 4240) (.tip 16817)) (.fork (.tip 10417) (.tip
    22769)))) (.fork (.fork (.fork (.tip 2688) (.tip 15200)) (.fork (.tip 8897) (.tip 21296)))
    (.fork (.fork (.tip 5760) (.tip 18304)) (.fork (.tip 12032) (.tip 24273)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 576) (.tip 25456)) (.tip 13104)) (.fork (.tip 7024) (.tip
    19392))) (.fork (.fork (.tip 3840) (.tip 16448)) (.fork (.tip 10048) (.tip 22401)))) (.fork
    (.fork (.fork (.fork (.tip 2304) (.tip 27040)) (.tip 14768)) (.fork (.tip 8560) (.tip 20929)))
    (.fork (.fork (.tip 5376) (.tip 17953)) (.fork (.tip 11664) (.tip 23920))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 1408) (.tip 26160)) (.tip 13936)) (.fork (.tip 7841) (.tip 20192)))
    (.fork (.fork (.tip 4608) (.tip 17217)) (.fork (.tip 10833) (.tip 23121)))) (.fork (.fork (.fork
    (.tip 3041) (.tip 15616)) (.fork (.tip 9264) (.tip 21664))) (.fork (.fork (.tip 6176) (.tip
    18673)) (.fork (.tip 12384) (.tip 24641)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 128) (.tip 24928)) (.tip 12656)) (.fork (.tip 6496) (.tip 18929))) (.fork (.fork
    (.tip 3328) (.tip 15936)) (.fork (.tip 9536) (.tip 21952)))) (.fork (.fork (.fork (.fork (.tip
    1744) (.tip 26496)) (.tip 14256)) (.fork (.tip 8097) (.tip 20448))) (.fork (.fork (.tip 4944)
    (.tip 17473)) (.fork (.tip 11136) (.tip 23409))))) (.fork (.fork (.fork (.fork (.fork (.tip 864)
    (.tip 25728)) (.tip 13440)) (.fork (.tip 7360) (.tip 19696))) (.fork (.fork (.tip 4128) (.tip
    16721)) (.fork (.tip 10320) (.tip 22688)))) (.fork (.fork (.fork (.tip 2577) (.tip 15105))
    (.fork (.tip 8816) (.tip 21216))) (.fork (.fork (.tip 5664) (.tip 18209)) (.fork (.tip 11952)
    (.tip 24192)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 480) (.tip 25344)) (.tip
    13008)) (.fork (.tip 6928) (.tip 19297))) (.fork (.fork (.tip 3760) (.tip 16336)) (.fork (.tip
    9936) (.tip 22320)))) (.fork (.fork (.fork (.fork (.tip 2208) (.tip 26929)) (.tip 14640)) (.fork
    (.tip 8480) (.tip 20832))) (.fork (.fork (.tip 5281) (.tip 17872)) (.fork (.tip 11552) (.tip
    23808))))) (.fork (.fork (.fork (.fork (.fork (.tip 1280) (.tip 26065)) (.tip 13840)) (.fork
    (.tip 7760) (.tip 20096))) (.fork (.fork (.tip 4528) (.tip 17137)) (.fork (.tip 10736) (.tip
    23025)))) (.fork (.fork (.fork (.tip 2960) (.tip 15504)) (.fork (.tip 9168) (.tip 21553)))
    (.fork (.fork (.tip 6080) (.tip 18576)) (.fork (.tip 12289) (.tip 24560))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 304) (.tip 25152)) (.tip 12816)) (.fork (.tip 6704)
    (.tip 19136))) (.fork (.fork (.tip 3552) (.tip 16144)) (.fork (.tip 9744) (.tip 22129)))) (.fork
    (.fork (.fork (.fork (.tip 1984) (.tip 26704)) (.tip 14432)) (.fork (.tip 8289) (.tip 20656)))
    (.fork (.fork (.tip 5120) (.tip 17681)) (.fork (.tip 11328) (.tip 23601))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 1073) (.tip 25889)) (.tip 13632)) (.fork (.tip 7569) (.tip 19904)))
    (.fork (.fork (.tip 4320) (.tip 16944)) (.fork (.tip 10528) (.tip 22864)))) (.fork (.fork (.fork
    (.tip 2785) (.tip 15281)) (.fork (.tip 8992) (.tip 21392))) (.fork (.fork (.tip 5841) (.tip
    18384)) (.fork (.tip 12128) (.tip 24369)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    688) (.tip 25552)) (.tip 13232)) (.fork (.tip 7136) (.tip 19473))) (.fork (.fork (.tip 3936)
    (.tip 16545)) (.fork (.tip 10129) (.tip 22496)))) (.fork (.fork (.fork (.tip 2385) (.tip 14896))
    (.fork (.tip 8656) (.tip 21040))) (.fork (.fork (.tip 5457) (.tip 18048)) (.fork (.tip 11776)
    (.tip 24000))))) (.fork (.fork (.fork (.fork (.fork (.tip 1536) (.tip 26272)) (.tip 14032))
    (.fork (.tip 7936) (.tip 20273))) (.fork (.fork (.tip 4720) (.tip 17312)) (.fork (.tip 10929)
    (.tip 23216)))) (.fork (.fork (.fork (.tip 3153) (.tip 15713)) (.fork (.tip 9345) (.tip 21760)))
    (.fork (.fork (.tip 6257) (.tip 18753)) (.fork (.tip 12480) (.tip 24736)))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 24800)) (.tip 12544))
    (.fork (.tip 6352) (.tip 18832))) (.fork (.fork (.tip 3216) (.tip 15777)) (.fork (.tip 9424)
    (.tip 21840)))) (.fork (.fork (.fork (.fork (.tip 1617) (.tip 26352)) (.tip 14096)) (.fork (.tip
    8000) (.tip 20336))) (.fork (.fork (.tip 4800) (.tip 17376)) (.fork (.tip 11008) (.tip
    23296))))) (.fork (.fork (.fork (.fork (.fork (.tip 753) (.tip 25617)) (.tip 13312)) (.fork
    (.tip 7232) (.tip 19568))) (.fork (.fork (.tip 4016) (.tip 16609)) (.fork (.tip 10208) (.tip
    22560)))) (.fork (.fork (.fork (.tip 2464) (.tip 14976)) (.fork (.tip 8705) (.tip 21104)))
    (.fork (.fork (.tip 5520) (.tip 18112)) (.fork (.tip 11840) (.tip 24064)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 368) (.tip 25232)) (.tip 12896)) (.fork (.tip 6800) (.tip
    19200))) (.fork (.fork (.tip 3632) (.tip 16193)) (.fork (.tip 9808) (.tip 22192)))) (.fork
    (.fork (.fork (.fork (.tip 2064) (.tip 26800)) (.tip 14528)) (.fork (.tip 8368) (.tip 20720)))
    (.fork (.fork (.tip 5184) (.tip 17760)) (.fork (.tip 11408) (.tip 23665))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 1152) (.tip 25953)) (.tip 13696)) (.fork (.tip 7648) (.tip 19969)))
    (.fork (.fork (.tip 4400) (.tip 17009)) (.fork (.tip 10624) (.tip 22913)))) (.fork (.fork (.fork
    (.tip 2864) (.tip 15360)) (.fork (.tip 9056) (.tip 21441))) (.fork (.fork (.tip 5936) (.tip
    18464)) (.fork (.tip 12192) (.tip 24432))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 192) (.tip 25024)) (.tip 12720)) (.fork (.tip 6592) (.tip 19008))) (.fork (.fork (.tip
    3408) (.tip 16001)) (.fork (.tip 9600) (.tip 22032)))) (.fork (.fork (.fork (.fork (.tip 1840)
    (.tip 26576)) (.tip 14320)) (.fork (.tip 8176) (.tip 20528))) (.fork (.fork (.tip 5008) (.tip
    17552)) (.fork (.tip 11216) (.tip 23473))))) (.fork (.fork (.fork (.fork (.fork (.tip 960) (.tip
    25792)) (.tip 13504)) (.fork (.tip 7456) (.tip 19776))) (.fork (.fork (.tip 4208) (.tip 16800))
    (.fork (.tip 10400) (.tip 22752)))) (.fork (.fork (.fork (.tip 2672) (.tip 15169)) (.fork (.tip
    8880) (.tip 21280))) (.fork (.fork (.tip 5729) (.tip 18273)) (.fork (.tip 12016) (.tip
    24256)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 545) (.tip 25424)) (.tip 13073))
    (.fork (.tip 6993) (.tip 19361))) (.fork (.fork (.tip 3824) (.tip 16416)) (.fork (.tip 10016)
    (.tip 22384)))) (.fork (.fork (.fork (.fork (.tip 2273) (.tip 27008)) (.tip 14736)) (.fork (.tip
    8544) (.tip 20912))) (.fork (.fork (.tip 5360) (.tip 17936)) (.fork (.tip 11632) (.tip
    23889))))) (.fork (.fork (.fork (.fork (.fork (.tip 1376) (.tip 26129)) (.tip 13905)) (.fork
    (.tip 7824) (.tip 20161))) (.fork (.fork (.tip 4592) (.tip 17200)) (.fork (.tip 10816) (.tip
    23104)))) (.fork (.fork (.fork (.tip 3024) (.tip 15584)) (.fork (.tip 9233) (.tip 21632)))
    (.fork (.fork (.tip 6145) (.tip 18656)) (.fork (.tip 12368) (.tip 24624)))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 97) (.tip 24896)) (.tip 12624)) (.fork (.tip
    6465) (.tip 18912))) (.fork (.fork (.tip 3297) (.tip 15904)) (.fork (.tip 9520) (.tip 21921))))
    (.fork (.fork (.fork (.fork (.tip 1728) (.tip 26480)) (.tip 14224)) (.fork (.tip 8080) (.tip
    20432))) (.fork (.fork (.tip 4928) (.tip 17457)) (.fork (.tip 11104) (.tip 23392))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 848) (.tip 25712)) (.tip 13408)) (.fork (.tip 7328) (.tip
    19664))) (.fork (.fork (.tip 4112) (.tip 16704)) (.fork (.tip 10304) (.tip 22656)))) (.fork
    (.fork (.fork (.tip 2560) (.tip 15088)) (.fork (.tip 8800) (.tip 21185))) (.fork (.fork (.tip
    5648) (.tip 18193)) (.fork (.tip 11921) (.tip 24160)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 464) (.tip 25328)) (.tip 12992)) (.fork (.tip 6897) (.tip 19281))) (.fork (.fork
    (.tip 3729) (.tip 16305)) (.fork (.tip 9904) (.tip 22288)))) (.fork (.fork (.fork (.fork (.tip
    2176) (.tip 26912)) (.tip 14608)) (.fork (.tip 8464) (.tip 20801))) (.fork (.fork (.tip 5264)
    (.tip 17840)) (.fork (.tip 11520) (.tip 23776))))) (.fork (.fork (.fork (.fork (.fork (.tip
    1248) (.tip 26048)) (.tip 13824)) (.fork (.tip 7744) (.tip 20064))) (.fork (.fork (.tip 4496)
    (.tip 17120)) (.fork (.tip 10705) (.tip 23008)))) (.fork (.fork (.fork (.tip 2944) (.tip 15472))
    (.fork (.tip 9137) (.tip 21536))) (.fork (.fork (.tip 6048) (.tip 18560)) (.fork (.tip 12272)
    (.tip 24528))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 273) (.tip 25121))
    (.tip 12800)) (.fork (.tip 6688) (.tip 19104))) (.fork (.fork (.tip 3520) (.tip 16113)) (.fork
    (.tip 9713) (.tip 22112)))) (.fork (.fork (.fork (.fork (.tip 1952) (.tip 26673)) (.tip 14400))
    (.fork (.tip 8273) (.tip 20640))) (.fork (.fork (.tip 5104) (.tip 17664)) (.fork (.tip 11297)
    (.tip 23584))))) (.fork (.fork (.fork (.fork (.fork (.tip 1056) (.tip 25873)) (.tip 13600))
    (.fork (.tip 7552) (.tip 19888))) (.fork (.fork (.tip 4304) (.tip 16912)) (.fork (.tip 10496)
    (.tip 22832)))) (.fork (.fork (.fork (.tip 2769) (.tip 15264)) (.fork (.tip 8976) (.tip 21360)))
    (.fork (.fork (.tip 5824) (.tip 18368)) (.fork (.tip 12112) (.tip 24352)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 656) (.tip 25521)) (.tip 13200)) (.fork (.tip 7104) (.tip
    19456))) (.fork (.fork (.tip 3920) (.tip 16529)) (.fork (.tip 10112) (.tip 22465)))) (.fork
    (.fork (.fork (.tip 2368) (.tip 14864)) (.fork (.tip 8625) (.tip 21008))) (.fork (.fork (.tip
    5440) (.tip 18017)) (.fork (.tip 11760) (.tip 23984))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 1504) (.tip 26256)) (.tip 14016)) (.fork (.tip 7920) (.tip 20256))) (.fork (.fork (.tip
    4704) (.tip 17296)) (.fork (.tip 10912) (.tip 23200)))) (.fork (.fork (.fork (.tip 3136) (.tip
    15696)) (.fork (.tip 9329) (.tip 21728))) (.fork (.fork (.tip 6240) (.tip 18736)) (.fork (.tip
    12464) (.tip 24705))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    64) (.tip 24833)) (.tip 12592)) (.fork (.tip 6416) (.tip 18864))) (.fork (.fork (.tip 3264)
    (.tip 15840)) (.fork (.tip 9472) (.tip 21888)))) (.fork (.fork (.fork (.fork (.tip 1680) (.tip
    26416)) (.tip 14160)) (.fork (.tip 8048) (.tip 20384))) (.fork (.fork (.tip 4864) (.tip 17424))
    (.fork (.tip 11056) (.tip 23344))))) (.fork (.fork (.fork (.fork (.fork (.tip 800) (.tip 25664))
    (.tip 13360)) (.fork (.tip 7280) (.tip 19616))) (.fork (.fork (.tip 4049) (.tip 16656)) (.fork
    (.tip 10256) (.tip 22608)))) (.fork (.fork (.fork (.tip 2512) (.tip 15024)) (.fork (.tip 8752)
    (.tip 21152))) (.fork (.fork (.tip 5584) (.tip 18145)) (.fork (.tip 11888) (.tip 24112))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 401) (.tip 25280)) (.tip 12944)) (.fork (.tip
    6849) (.tip 19233))) (.fork (.fork (.tip 3680) (.tip 16256)) (.fork (.tip 9840) (.tip 22240))))
    (.fork (.fork (.fork (.fork (.tip 2112) (.tip 26864)) (.tip 14561)) (.fork (.tip 8416) (.tip
    20768))) (.fork (.fork (.tip 5217) (.tip 17793)) (.fork (.tip 11472) (.tip 23728))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 1185) (.tip 26000)) (.tip 13760)) (.fork (.tip 7696) (.tip
    20016))) (.fork (.fork (.tip 4448) (.tip 17072)) (.fork (.tip 10672) (.tip 22961)))) (.fork
    (.fork (.fork (.tip 2896) (.tip 15408)) (.fork (.tip 9089) (.tip 21488))) (.fork (.fork (.tip
    6000) (.tip 18512)) (.fork (.tip 12225) (.tip 24480))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 225) (.tip 25088)) (.tip 12753)) (.fork (.tip 6640) (.tip 19056))) (.fork
    (.fork (.tip 3456) (.tip 16064)) (.fork (.tip 9664) (.tip 22064)))) (.fork (.fork (.fork (.fork
    (.tip 1904) (.tip 26624)) (.tip 14353)) (.fork (.tip 8224) (.tip 20592))) (.fork (.fork (.tip
    5056) (.tip 17616)) (.fork (.tip 11264) (.tip 23536))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 1009) (.tip 25825)) (.tip 13552)) (.fork (.tip 7504) (.tip 19825))) (.fork (.fork (.tip
    4256) (.tip 16848)) (.fork (.tip 10448) (.tip 22800)))) (.fork (.fork (.fork (.tip 2720) (.tip
    15216)) (.fork (.tip 8928) (.tip 21313))) (.fork (.fork (.tip 5776) (.tip 18321)) (.fork (.tip
    12064) (.tip 24304)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 592) (.tip 25472))
    (.tip 13136)) (.fork (.tip 7056) (.tip 19408))) (.fork (.fork (.tip 3857) (.tip 16480)) (.fork
    (.tip 10065) (.tip 22432)))) (.fork (.fork (.fork (.tip 2321) (.tip 14800)) (.fork (.tip 8577)
    (.tip 20960))) (.fork (.fork (.tip 5393) (.tip 17984)) (.fork (.tip 11696) (.tip 23936)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 1440) (.tip 26192)) (.tip 13968)) (.fork (.tip 7872)
    (.tip 20208))) (.fork (.fork (.tip 4640) (.tip 17248)) (.fork (.tip 10864) (.tip 23152))))
    (.fork (.fork (.fork (.tip 3072) (.tip 15648)) (.fork (.tip 9281) (.tip 21681))) (.fork (.fork
    (.tip 6192) (.tip 18704)) (.fork (.tip 12416) (.tip 24672)))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 144) (.tip 24960)) (.tip 12672)) (.fork (.tip 6528) (.tip
    18960))) (.fork (.fork (.tip 3345) (.tip 15968)) (.fork (.tip 9553) (.tip 21969)))) (.fork
    (.fork (.fork (.fork (.tip 1776) (.tip 26513)) (.tip 14272)) (.fork (.tip 8128) (.tip 20480)))
    (.fork (.fork (.tip 4961) (.tip 17504)) (.fork (.tip 11153) (.tip 23440))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 896) (.tip 25744)) (.tip 13456)) (.fork (.tip 7392) (.tip 19728)))
    (.fork (.fork (.tip 4160) (.tip 16752)) (.fork (.tip 10352) (.tip 22704)))) (.fork (.fork (.fork
    (.tip 2608) (.tip 15136)) (.fork (.tip 8833) (.tip 21232))) (.fork (.fork (.tip 5696) (.tip
    18240)) (.fork (.tip 11968) (.tip 24209)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    497) (.tip 25360)) (.tip 13040)) (.fork (.tip 6944) (.tip 19328))) (.fork (.fork (.tip 3776)
    (.tip 16352)) (.fork (.tip 9968) (.tip 22336)))) (.fork (.fork (.fork (.fork (.tip 2240) (.tip
    26960)) (.tip 14672)) (.fork (.tip 8496) (.tip 20848))) (.fork (.fork (.tip 5312) (.tip 17888))
    (.fork (.tip 11569) (.tip 23840))))) (.fork (.fork (.fork (.fork (.fork (.tip 1312) (.tip
    26096)) (.tip 13857)) (.fork (.tip 7777) (.tip 20128))) (.fork (.fork (.tip 4544) (.tip 17153))
    (.fork (.tip 10768) (.tip 23056)))) (.fork (.fork (.fork (.tip 2992) (.tip 15536)) (.fork (.tip
    9184) (.tip 21584))) (.fork (.fork (.tip 6097) (.tip 18608)) (.fork (.tip 12320) (.tip
    24576))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 320) (.tip 25169)) (.tip
    12848)) (.fork (.tip 6736) (.tip 19152))) (.fork (.fork (.tip 3584) (.tip 16160)) (.fork (.tip
    9760) (.tip 22145)))) (.fork (.fork (.fork (.fork (.tip 2001) (.tip 26736)) (.tip 14464)) (.fork
    (.tip 8320) (.tip 20673))) (.fork (.fork (.tip 5136) (.tip 17712)) (.fork (.tip 11345) (.tip
    23632))))) (.fork (.fork (.fork (.fork (.fork (.tip 1104) (.tip 25920)) (.tip 13648)) (.fork
    (.tip 7600) (.tip 19920))) (.fork (.fork (.tip 4352) (.tip 16960)) (.fork (.tip 10560) (.tip
    22880)))) (.fork (.fork (.fork (.tip 2816) (.tip 15312)) (.fork (.tip 9009) (.tip 21408)))
    (.fork (.fork (.tip 5872) (.tip 18416)) (.fork (.tip 12145) (.tip 24400)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 704) (.tip 25584)) (.tip 13264)) (.fork (.tip 7168) (.tip
    19504))) (.fork (.fork (.tip 3968) (.tip 16576)) (.fork (.tip 10160) (.tip 22512)))) (.fork
    (.fork (.fork (.tip 2416) (.tip 14928)) (.fork (.tip 8672) (.tip 21057))) (.fork (.fork (.tip
    5473) (.tip 18065)) (.fork (.tip 11793) (.tip 24017))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 1568) (.tip 26304)) (.tip 14049)) (.fork (.tip 7953) (.tip 20304))) (.fork (.fork (.tip
    4752) (.tip 17328)) (.fork (.tip 10960) (.tip 23233)))) (.fork (.fork (.fork (.tip 3169) (.tip
    15744)) (.fork (.tip 9376) (.tip 21792))) (.fork (.fork (.tip 6288) (.tip 18784)) (.fork (.tip
    12497) (.tip 24752))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 1) (.tip 24784)) (.tip 12528)) (.fork (.tip 6336) (.tip 18816))) (.fork
    (.fork (.tip 3201) (.tip 15776)) (.fork (.tip 9409) (.tip 21825)))) (.fork (.fork (.fork (.fork
    (.tip 1616) (.tip 26336)) (.tip 14081)) (.fork (.tip 7984) (.tip 20321))) (.fork (.fork (.tip
    4784) (.tip 17361)) (.fork (.tip 10992) (.tip 23280))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 752) (.tip 25616)) (.tip 13296)) (.fork (.tip 7216) (.tip 19552))) (.fork (.fork (.tip
    4000) (.tip 16608)) (.fork (.tip 10193) (.tip 22544)))) (.fork (.fork (.fork (.tip 2448) (.tip
    14960)) (.fork (.tip 8704) (.tip 21089))) (.fork (.fork (.tip 5505) (.tip 18096)) (.fork (.tip
    11825) (.tip 24049)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 352) (.tip 25216))
    (.tip 12880)) (.fork (.tip 6784) (.tip 19184))) (.fork (.fork (.tip 3616) (.tip 16192)) (.fork
    (.tip 9792) (.tip 22177)))) (.fork (.fork (.fork (.fork (.tip 2048) (.tip 26784)) (.tip 14512))
    (.fork (.tip 8352) (.tip 20705))) (.fork (.fork (.tip 5168) (.tip 17744)) (.fork (.tip 11392)
    (.tip 23664))))) (.fork (.fork (.fork (.fork (.fork (.tip 1137) (.tip 25952)) (.tip 13680))
    (.fork (.tip 7633) (.tip 19968))) (.fork (.fork (.tip 4384) (.tip 17008)) (.fork (.tip 10608)
    (.tip 22912)))) (.fork (.fork (.fork (.tip 2848) (.tip 15345)) (.fork (.tip 9041) (.tip 21440)))
    (.fork (.fork (.tip 5920) (.tip 18448)) (.fork (.tip 12177) (.tip 24417))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 176) (.tip 25008)) (.tip 12704)) (.fork (.tip 6576)
    (.tip 18993))) (.fork (.fork (.tip 3392) (.tip 16000)) (.fork (.tip 9584) (.tip 22016)))) (.fork
    (.fork (.fork (.fork (.tip 1824) (.tip 26560)) (.tip 14304)) (.fork (.tip 8160) (.tip 20512)))
    (.fork (.fork (.tip 4993) (.tip 17536)) (.fork (.tip 11200) (.tip 23472))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 944) (.tip 25776)) (.tip 13488)) (.fork (.tip 7440) (.tip 19761)))
    (.fork (.fork (.tip 4192) (.tip 16785)) (.fork (.tip 10384) (.tip 22737)))) (.fork (.fork (.fork
    (.tip 2656) (.tip 15168)) (.fork (.tip 8865) (.tip 21264))) (.fork (.fork (.tip 5728) (.tip
    18272)) (.fork (.tip 12000) (.tip 24241)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    544) (.tip 25408)) (.tip 13072)) (.fork (.tip 6992) (.tip 19360))) (.fork (.fork (.tip 3808)
    (.tip 16400)) (.fork (.tip 10001) (.tip 22369)))) (.fork (.fork (.fork (.fork (.tip 2272) (.tip
    26993)) (.tip 14720)) (.fork (.tip 8528) (.tip 20896))) (.fork (.fork (.tip 5344) (.tip 17920))
    (.fork (.tip 11616) (.tip 23888))))) (.fork (.fork (.fork (.fork (.fork (.tip 1360) (.tip
    26128)) (.tip 13904)) (.fork (.tip 7809) (.tip 20160))) (.fork (.fork (.tip 4576) (.tip 17185))
    (.fork (.tip 10800) (.tip 23088)))) (.fork (.fork (.fork (.tip 3009) (.tip 15568)) (.fork (.tip
    9232) (.tip 21616))) (.fork (.fork (.tip 6144) (.tip 18640)) (.fork (.tip 12352) (.tip
    24609)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 96) (.tip 24880))
    (.tip 12609)) (.fork (.tip 6464) (.tip 18896))) (.fork (.fork (.tip 3296) (.tip 15888)) (.fork
    (.tip 9504) (.tip 21920)))) (.fork (.fork (.fork (.fork (.tip 1712) (.tip 26464)) (.tip 14208))
    (.fork (.tip 8065) (.tip 20416))) (.fork (.fork (.tip 4912) (.tip 17456)) (.fork (.tip 11089)
    (.tip 23376))))) (.fork (.fork (.fork (.fork (.fork (.tip 832) (.tip 25696)) (.tip 13393))
    (.fork (.tip 7312) (.tip 19648))) (.fork (.fork (.tip 4096) (.tip 16688)) (.fork (.tip 10288)
    (.tip 22640)))) (.fork (.fork (.fork (.tip 2545) (.tip 15072)) (.fork (.tip 8784) (.tip 21184)))
    (.fork (.fork (.tip 5632) (.tip 18192)) (.fork (.tip 11920) (.tip 24145)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 448) (.tip 25312)) (.tip 12976)) (.fork (.tip 6896) (.tip
    19280))) (.fork (.fork (.tip 3728) (.tip 16304)) (.fork (.tip 9888) (.tip 22272)))) (.fork
    (.fork (.fork (.fork (.tip 2160) (.tip 26896)) (.tip 14593)) (.fork (.tip 8448) (.tip 20800)))
    (.fork (.fork (.tip 5249) (.tip 17825)) (.fork (.tip 11505) (.tip 23760))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 1232) (.tip 26032)) (.tip 13808)) (.fork (.tip 7728) (.tip 20048)))
    (.fork (.fork (.tip 4480) (.tip 17105)) (.fork (.tip 10704) (.tip 22992)))) (.fork (.fork (.fork
    (.tip 2928) (.tip 15456)) (.fork (.tip 9136) (.tip 21520))) (.fork (.fork (.tip 6033) (.tip
    18544)) (.fork (.tip 12257) (.tip 24512))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 272) (.tip 25120)) (.tip 12785)) (.fork (.tip 6672) (.tip 19089))) (.fork (.fork (.tip
    3504) (.tip 16112)) (.fork (.tip 9712) (.tip 22096)))) (.fork (.fork (.fork (.fork (.tip 1937)
    (.tip 26672)) (.tip 14384)) (.fork (.tip 8272) (.tip 20624))) (.fork (.fork (.tip 5088) (.tip
    17648)) (.fork (.tip 11296) (.tip 23568))))) (.fork (.fork (.fork (.fork (.fork (.tip 1041)
    (.tip 25872)) (.tip 13585)) (.fork (.tip 7536) (.tip 19872))) (.fork (.fork (.tip 4288) (.tip
    16896)) (.fork (.tip 10481) (.tip 22817)))) (.fork (.fork (.fork (.tip 2768) (.tip 15248))
    (.fork (.tip 8960) (.tip 21345))) (.fork (.fork (.tip 5808) (.tip 18353)) (.fork (.tip 12096)
    (.tip 24336)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 640) (.tip 25520)) (.tip
    13184)) (.fork (.tip 7088) (.tip 19440))) (.fork (.fork (.tip 3904) (.tip 16528)) (.fork (.tip
    10096) (.tip 22464)))) (.fork (.fork (.fork (.tip 2353) (.tip 14848)) (.fork (.tip 8624) (.tip
    20992))) (.fork (.fork (.tip 5425) (.tip 18016)) (.fork (.tip 11744) (.tip 23968))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 1488) (.tip 26240)) (.tip 14000)) (.fork (.tip 7904) (.tip
    20241))) (.fork (.fork (.tip 4688) (.tip 17280)) (.fork (.tip 10896) (.tip 23184)))) (.fork
    (.fork (.fork (.tip 3120) (.tip 15681)) (.fork (.tip 9328) (.tip 21713))) (.fork (.fork (.tip
    6225) (.tip 18721)) (.fork (.tip 12448) (.tip 24704))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 48) (.tip 24832)) (.tip 12576)) (.fork (.tip 6400) (.tip
    18849))) (.fork (.fork (.tip 3248) (.tip 15824)) (.fork (.tip 9457) (.tip 21873)))) (.fork
    (.fork (.fork (.fork (.tip 1664) (.tip 26400)) (.tip 14144)) (.fork (.tip 8032) (.tip 20369)))
    (.fork (.fork (.tip 4848) (.tip 17408)) (.fork (.tip 11040) (.tip 23328))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 785) (.tip 25649)) (.tip 13344)) (.fork (.tip 7265) (.tip 19600)))
    (.fork (.fork (.tip 4048) (.tip 16641)) (.fork (.tip 10240) (.tip 22592)))) (.fork (.fork (.fork
    (.tip 2496) (.tip 15008)) (.fork (.tip 8737) (.tip 21136))) (.fork (.fork (.tip 5568) (.tip
    18144)) (.fork (.tip 11872) (.tip 24096)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    400) (.tip 25264)) (.tip 12928)) (.fork (.tip 6848) (.tip 19232))) (.fork (.fork (.tip 3664)
    (.tip 16240)) (.fork (.tip 9825) (.tip 22224)))) (.fork (.fork (.fork (.fork (.tip 2096) (.tip
    26848)) (.tip 14560)) (.fork (.tip 8401) (.tip 20752))) (.fork (.fork (.tip 5216) (.tip 17792))
    (.fork (.tip 11456) (.tip 23712))))) (.fork (.fork (.fork (.fork (.fork (.tip 1184) (.tip
    25985)) (.tip 13744)) (.fork (.tip 7681) (.tip 20001))) (.fork (.fork (.tip 4433) (.tip 17056))
    (.fork (.tip 10656) (.tip 22960)))) (.fork (.fork (.fork (.tip 2881) (.tip 15392)) (.fork (.tip
    9088) (.tip 21473))) (.fork (.fork (.tip 5984) (.tip 18496)) (.fork (.tip 12224) (.tip
    24464))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 224) (.tip 25072)) (.tip
    12752)) (.fork (.tip 6625) (.tip 19040))) (.fork (.fork (.tip 3440) (.tip 16048)) (.fork (.tip
    9648) (.tip 22049)))) (.fork (.fork (.fork (.fork (.tip 1888) (.tip 26609)) (.tip 14352)) (.fork
    (.tip 8209) (.tip 20576))) (.fork (.fork (.tip 5040) (.tip 17600)) (.fork (.tip 11248) (.tip
    23520))))) (.fork (.fork (.fork (.fork (.fork (.tip 1008) (.tip 25824)) (.tip 13536)) (.fork
    (.tip 7488) (.tip 19824))) (.fork (.fork (.tip 4241) (.tip 16832)) (.fork (.tip 10432) (.tip
    22784)))) (.fork (.fork (.fork (.tip 2704) (.tip 15201)) (.fork (.tip 8912) (.tip 21312)))
    (.fork (.fork (.tip 5761) (.tip 18320)) (.fork (.tip 12048) (.tip 24288)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 577) (.tip 25457)) (.tip 13120)) (.fork (.tip 7040) (.tip
    19393))) (.fork (.fork (.tip 3856) (.tip 16464)) (.fork (.tip 10064) (.tip 22416)))) (.fork
    (.fork (.fork (.fork (.tip 2320) (.tip 27056)) (.tip 14784)) (.fork (.tip 8576) (.tip 20944)))
    (.fork (.fork (.tip 5392) (.tip 17968)) (.fork (.tip 11680) (.tip 23921))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 1424) (.tip 26176)) (.tip 13952)) (.fork (.tip 7856) (.tip 20193)))
    (.fork (.fork (.tip 4624) (.tip 17232)) (.fork (.tip 10848) (.tip 23136)))) (.fork (.fork (.fork
    (.tip 3056) (.tip 15632)) (.fork (.tip 9280) (.tip 21680))) (.fork (.fork (.tip 6177) (.tip
    18688)) (.fork (.tip 12400) (.tip 24656)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 129) (.tip 24944)) (.tip 12657)) (.fork (.tip 6512) (.tip 18944))) (.fork (.fork
    (.tip 3344) (.tip 15952)) (.fork (.tip 9552) (.tip 21968)))) (.fork (.fork (.fork (.fork (.tip
    1760) (.tip 26512)) (.tip 14257)) (.fork (.tip 8112) (.tip 20464))) (.fork (.fork (.tip 4960)
    (.tip 17488)) (.fork (.tip 11152) (.tip 23424))))) (.fork (.fork (.fork (.fork (.fork (.tip 880)
    (.tip 25729)) (.tip 13441)) (.fork (.tip 7376) (.tip 19712))) (.fork (.fork (.tip 4144) (.tip
    16736)) (.fork (.tip 10336) (.tip 22689)))) (.fork (.fork (.fork (.tip 2592) (.tip 15120))
    (.fork (.tip 8832) (.tip 21217))) (.fork (.fork (.tip 5680) (.tip 18224)) (.fork (.tip 11953)
    (.tip 24208)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 496) (.tip 25345)) (.tip
    13024)) (.fork (.tip 6929) (.tip 19312))) (.fork (.fork (.tip 3761) (.tip 16337)) (.fork (.tip
    9952) (.tip 22321)))) (.fork (.fork (.fork (.fork (.tip 2224) (.tip 26944)) (.tip 14656)) (.fork
    (.tip 8481) (.tip 20833))) (.fork (.fork (.tip 5296) (.tip 17873)) (.fork (.tip 11568) (.tip
    23824))))) (.fork (.fork (.fork (.fork (.fork (.tip 1296) (.tip 26080)) (.tip 13856)) (.fork
    (.tip 7776) (.tip 20112))) (.fork (.fork (.tip 4529) (.tip 17152)) (.fork (.tip 10752) (.tip
    23040)))) (.fork (.fork (.fork (.tip 2976) (.tip 15520)) (.fork (.tip 9169) (.tip 21568)))
    (.fork (.fork (.tip 6096) (.tip 18592)) (.fork (.tip 12304) (.tip 24561))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 305) (.tip 25168)) (.tip 12832)) (.fork (.tip 6720)
    (.tip 19137))) (.fork (.fork (.tip 3568) (.tip 16145)) (.fork (.tip 9745) (.tip 22144)))) (.fork
    (.fork (.fork (.fork (.tip 2000) (.tip 26720)) (.tip 14448)) (.fork (.tip 8304) (.tip 20672)))
    (.fork (.fork (.tip 5121) (.tip 17696)) (.fork (.tip 11344) (.tip 23616))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 1088) (.tip 25904)) (.tip 13633)) (.fork (.tip 7584) (.tip 19905)))
    (.fork (.fork (.tip 4336) (.tip 16945)) (.fork (.tip 10544) (.tip 22865)))) (.fork (.fork (.fork
    (.tip 2800) (.tip 15296)) (.fork (.tip 9008) (.tip 21393))) (.fork (.fork (.tip 5856) (.tip
    18400)) (.fork (.tip 12144) (.tip 24384)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    689) (.tip 25568)) (.tip 13248)) (.fork (.tip 7152) (.tip 19488))) (.fork (.fork (.tip 3952)
    (.tip 16560)) (.fork (.tip 10144) (.tip 22497)))) (.fork (.fork (.fork (.tip 2400) (.tip 14912))
    (.fork (.tip 8657) (.tip 21056))) (.fork (.fork (.tip 5472) (.tip 18064)) (.fork (.tip 11792)
    (.tip 24016))))) (.fork (.fork (.fork (.fork (.fork (.tip 1552) (.tip 26288)) (.tip 14048))
    (.fork (.tip 7952) (.tip 20288))) (.fork (.fork (.tip 4736) (.tip 17313)) (.fork (.tip 10944)
    (.tip 23232)))) (.fork (.fork (.fork (.tip 3168) (.tip 15728)) (.fork (.tip 9360) (.tip 21776)))
    (.fork (.fork (.tip 6272) (.tip 18768)) (.fork (.tip 12496) (.tip 24737)))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 32) (.tip 24801)) (.tip 12560))
    (.fork (.tip 6368) (.tip 18833))) (.fork (.fork (.tip 3232) (.tip 15792)) (.fork (.tip 9440)
    (.tip 21856)))) (.fork (.fork (.fork (.fork (.tip 1632) (.tip 26368)) (.tip 14112)) (.fork (.tip
    8016) (.tip 20352))) (.fork (.fork (.tip 4816) (.tip 17377)) (.fork (.tip 11024) (.tip
    23312))))) (.fork (.fork (.fork (.fork (.fork (.tip 768) (.tip 25632)) (.tip 13328)) (.fork
    (.tip 7248) (.tip 19569))) (.fork (.fork (.tip 4017) (.tip 16624)) (.fork (.tip 10224) (.tip
    22561)))) (.fork (.fork (.fork (.tip 2480) (.tip 14992)) (.fork (.tip 8720) (.tip 21120)))
    (.fork (.fork (.tip 5536) (.tip 18128)) (.fork (.tip 11856) (.tip 24080)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 369) (.tip 25233)) (.tip 12912)) (.fork (.tip 6816) (.tip
    19216))) (.fork (.fork (.tip 3633) (.tip 16208)) (.fork (.tip 9809) (.tip 22208)))) (.fork
    (.fork (.fork (.fork (.tip 2065) (.tip 26816)) (.tip 14529)) (.fork (.tip 8384) (.tip 20736)))
    (.fork (.fork (.tip 5185) (.tip 17761)) (.fork (.tip 11424) (.tip 23680))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 1168) (.tip 25968)) (.tip 13712)) (.fork (.tip 7664) (.tip 19984)))
    (.fork (.fork (.tip 4416) (.tip 17024)) (.fork (.tip 10640) (.tip 22928)))) (.fork (.fork (.fork
    (.tip 2865) (.tip 15361)) (.fork (.tip 9057) (.tip 21456))) (.fork (.fork (.tip 5952) (.tip
    18480)) (.fork (.tip 12193) (.tip 24448))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 193) (.tip 25040)) (.tip 12721)) (.fork (.tip 6608) (.tip 19024))) (.fork (.fork (.tip
    3409) (.tip 16016)) (.fork (.tip 9616) (.tip 22033)))) (.fork (.fork (.fork (.fork (.tip 1856)
    (.tip 26592)) (.tip 14321)) (.fork (.tip 8192) (.tip 20544))) (.fork (.fork (.tip 5024) (.tip
    17568)) (.fork (.tip 11217) (.tip 23488))))) (.fork (.fork (.fork (.fork (.fork (.tip 976) (.tip
    25808)) (.tip 13520)) (.fork (.tip 7457) (.tip 19792))) (.fork (.fork (.tip 4224) (.tip 16816))
    (.fork (.tip 10416) (.tip 22768)))) (.fork (.fork (.fork (.tip 2673) (.tip 15184)) (.fork (.tip
    8896) (.tip 21281))) (.fork (.fork (.tip 5744) (.tip 18288)) (.fork (.tip 12017) (.tip
    24272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 560) (.tip 25440)) (.tip 13088))
    (.fork (.tip 7008) (.tip 19376))) (.fork (.fork (.tip 3825) (.tip 16432)) (.fork (.tip 10032)
    (.tip 22400)))) (.fork (.fork (.fork (.fork (.tip 2288) (.tip 27024)) (.tip 14752)) (.fork (.tip
    8545) (.tip 20928))) (.fork (.fork (.tip 5361) (.tip 17952)) (.fork (.tip 11648) (.tip
    23904))))) (.fork (.fork (.fork (.fork (.fork (.tip 1392) (.tip 26144)) (.tip 13920)) (.fork
    (.tip 7840) (.tip 20176))) (.fork (.fork (.tip 4593) (.tip 17216)) (.fork (.tip 10832) (.tip
    23120)))) (.fork (.fork (.fork (.tip 3040) (.tip 15600)) (.fork (.tip 9248) (.tip 21648)))
    (.fork (.fork (.tip 6160) (.tip 18672)) (.fork (.tip 12369) (.tip 24640)))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 112) (.tip 24912)) (.tip 12640)) (.fork (.tip
    6480) (.tip 18928))) (.fork (.fork (.tip 3312) (.tip 15920)) (.fork (.tip 9521) (.tip 21936))))
    (.fork (.fork (.fork (.fork (.tip 1729) (.tip 26481)) (.tip 14240)) (.fork (.tip 8096) (.tip
    20433))) (.fork (.fork (.tip 4929) (.tip 17472)) (.fork (.tip 11120) (.tip 23408))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 849) (.tip 25713)) (.tip 13424)) (.fork (.tip 7344) (.tip
    19680))) (.fork (.fork (.tip 4113) (.tip 16720)) (.fork (.tip 10305) (.tip 22672)))) (.fork
    (.fork (.fork (.tip 2576) (.tip 15104)) (.fork (.tip 8801) (.tip 21200))) (.fork (.fork (.tip
    5649) (.tip 18208)) (.fork (.tip 11936) (.tip 24176)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 465) (.tip 25329)) (.tip 12993)) (.fork (.tip 6912) (.tip 19296))) (.fork (.fork
    (.tip 3744) (.tip 16320)) (.fork (.tip 9920) (.tip 22304)))) (.fork (.fork (.fork (.fork (.tip
    2192) (.tip 26928)) (.tip 14624)) (.fork (.tip 8465) (.tip 20816))) (.fork (.fork (.tip 5280)
    (.tip 17856)) (.fork (.tip 11536) (.tip 23792))))) (.fork (.fork (.fork (.fork (.fork (.tip
    1264) (.tip 26064)) (.tip 13825)) (.fork (.tip 7745) (.tip 20080))) (.fork (.fork (.tip 4512)
    (.tip 17136)) (.fork (.tip 10720) (.tip 23024)))) (.fork (.fork (.fork (.tip 2945) (.tip 15488))
    (.fork (.tip 9152) (.tip 21552))) (.fork (.fork (.tip 6064) (.tip 18561)) (.fork (.tip 12288)
    (.tip 24544))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 288) (.tip 25136))
    (.tip 12801)) (.fork (.tip 6689) (.tip 19120))) (.fork (.fork (.tip 3536) (.tip 16128)) (.fork
    (.tip 9728) (.tip 22128)))) (.fork (.fork (.fork (.fork (.tip 1968) (.tip 26688)) (.tip 14416))
    (.fork (.tip 8288) (.tip 20641))) (.fork (.fork (.tip 5105) (.tip 17680)) (.fork (.tip 11312)
    (.tip 23600))))) (.fork (.fork (.fork (.fork (.fork (.tip 1072) (.tip 25888)) (.tip 13616))
    (.fork (.tip 7568) (.tip 19889))) (.fork (.fork (.tip 4305) (.tip 16928)) (.fork (.tip 10512)
    (.tip 22848)))) (.fork (.fork (.fork (.tip 2784) (.tip 15280)) (.fork (.tip 8977) (.tip 21376)))
    (.fork (.fork (.tip 5840) (.tip 18369)) (.fork (.tip 12113) (.tip 24368)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 672) (.tip 25536)) (.tip 13216)) (.fork (.tip 7120) (.tip
    19472))) (.fork (.fork (.tip 3921) (.tip 16544)) (.fork (.tip 10128) (.tip 22480)))) (.fork
    (.fork (.fork (.tip 2384) (.tip 14880)) (.fork (.tip 8640) (.tip 21024))) (.fork (.fork (.tip
    5456) (.tip 18032)) (.fork (.tip 11761) (.tip 23985))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 1520) (.tip 26257)) (.tip 14017)) (.fork (.tip 7921) (.tip 20272))) (.fork (.fork (.tip
    4705) (.tip 17297)) (.fork (.tip 10928) (.tip 23201)))) (.fork (.fork (.fork (.tip 3152) (.tip
    15712)) (.fork (.tip 9344) (.tip 21744))) (.fork (.fork (.tip 6256) (.tip 18752)) (.fork (.tip
    12465) (.tip 24720))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    80) (.tip 24848)) (.tip 12593)) (.fork (.tip 6432) (.tip 18880))) (.fork (.fork (.tip 3265)
    (.tip 15856)) (.fork (.tip 9488) (.tip 21904)))) (.fork (.fork (.fork (.fork (.tip 1696) (.tip
    26432)) (.tip 14176)) (.fork (.tip 8049) (.tip 20385))) (.fork (.fork (.tip 4880) (.tip 17425))
    (.fork (.tip 11072) (.tip 23345))))) (.fork (.fork (.fork (.fork (.fork (.tip 816) (.tip 25665))
    (.tip 13376)) (.fork (.tip 7296) (.tip 19632))) (.fork (.fork (.tip 4064) (.tip 16672)) (.fork
    (.tip 10257) (.tip 22609)))) (.fork (.fork (.fork (.tip 2528) (.tip 15040)) (.fork (.tip 8768)
    (.tip 21153))) (.fork (.fork (.tip 5600) (.tip 18160)) (.fork (.tip 11889) (.tip 24128))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 416) (.tip 25296)) (.tip 12960)) (.fork (.tip
    6864) (.tip 19248))) (.fork (.fork (.tip 3696) (.tip 16272)) (.fork (.tip 9856) (.tip 22256))))
    (.fork (.fork (.fork (.fork (.tip 2128) (.tip 26865)) (.tip 14576)) (.fork (.tip 8432) (.tip
    20769))) (.fork (.fork (.tip 5232) (.tip 17808)) (.fork (.tip 11488) (.tip 23729))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 1200) (.tip 26016)) (.tip 13776)) (.fork (.tip 7712) (.tip
    20032))) (.fork (.fork (.tip 4464) (.tip 17088)) (.fork (.tip 10673) (.tip 22976)))) (.fork
    (.fork (.fork (.tip 2912) (.tip 15424)) (.fork (.tip 9104) (.tip 21504))) (.fork (.fork (.tip
    6016) (.tip 18528)) (.fork (.tip 12240) (.tip 24496))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 240) (.tip 25089)) (.tip 12768)) (.fork (.tip 6656) (.tip 19072))) (.fork
    (.fork (.tip 3472) (.tip 16080)) (.fork (.tip 9680) (.tip 22080)))) (.fork (.fork (.fork (.fork
    (.tip 1920) (.tip 26640)) (.tip 14368)) (.fork (.tip 8240) (.tip 20608))) (.fork (.fork (.tip
    5072) (.tip 17617)) (.fork (.tip 11265) (.tip 23537))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 1024) (.tip 25840)) (.tip 13568)) (.fork (.tip 7505) (.tip 19840))) (.fork (.fork (.tip
    4272) (.tip 16864)) (.fork (.tip 10464) (.tip 22801)))) (.fork (.fork (.fork (.tip 2736) (.tip
    15232)) (.fork (.tip 8944) (.tip 21328))) (.fork (.fork (.tip 5792) (.tip 18336)) (.fork (.tip
    12065) (.tip 24320)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 608) (.tip 25488))
    (.tip 13152)) (.fork (.tip 7057) (.tip 19424))) (.fork (.fork (.tip 3872) (.tip 16496)) (.fork
    (.tip 10080) (.tip 22433)))) (.fork (.fork (.fork (.tip 2336) (.tip 14816)) (.fork (.tip 8592)
    (.tip 20961))) (.fork (.fork (.tip 5408) (.tip 17985)) (.fork (.tip 11712) (.tip 23952)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 1456) (.tip 26208)) (.tip 13969)) (.fork (.tip 7873)
    (.tip 20224))) (.fork (.fork (.tip 4656) (.tip 17249)) (.fork (.tip 10880) (.tip 23153))))
    (.fork (.fork (.fork (.tip 3088) (.tip 15664)) (.fork (.tip 9296) (.tip 21696))) (.fork (.fork
    (.tip 6208) (.tip 18705)) (.fork (.tip 12432) (.tip 24673)))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 160) (.tip 24976)) (.tip 12688)) (.fork (.tip 6544) (.tip
    18976))) (.fork (.fork (.tip 3360) (.tip 15969)) (.fork (.tip 9568) (.tip 21984)))) (.fork
    (.fork (.fork (.fork (.tip 1792) (.tip 26528)) (.tip 14288)) (.fork (.tip 8144) (.tip 20496)))
    (.fork (.fork (.tip 4976) (.tip 17505)) (.fork (.tip 11168) (.tip 23441))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 912) (.tip 25760)) (.tip 13472)) (.fork (.tip 7408) (.tip 19744)))
    (.fork (.fork (.tip 4176) (.tip 16768)) (.fork (.tip 10353) (.tip 22720)))) (.fork (.fork (.fork
    (.tip 2624) (.tip 15152)) (.fork (.tip 8848) (.tip 21248))) (.fork (.fork (.tip 5697) (.tip
    18256)) (.fork (.tip 11984) (.tip 24224)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    512) (.tip 25376)) (.tip 13041)) (.fork (.tip 6960) (.tip 19329))) (.fork (.fork (.tip 3792)
    (.tip 16368)) (.fork (.tip 9984) (.tip 22352)))) (.fork (.fork (.fork (.fork (.tip 2241) (.tip
    26976)) (.tip 14688)) (.fork (.tip 8512) (.tip 20864))) (.fork (.fork (.tip 5313) (.tip 17904))
    (.fork (.tip 11584) (.tip 23856))))) (.fork (.fork (.fork (.fork (.fork (.tip 1328) (.tip
    26097)) (.tip 13872)) (.fork (.tip 7792) (.tip 20129))) (.fork (.fork (.tip 4545) (.tip 17168))
    (.fork (.tip 10769) (.tip 23057)))) (.fork (.fork (.fork (.tip 2993) (.tip 15537)) (.fork (.tip
    9200) (.tip 21585))) (.fork (.fork (.tip 6112) (.tip 18609)) (.fork (.tip 12321) (.tip
    24592))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 336) (.tip 25184)) (.tip
    12849)) (.fork (.tip 6752) (.tip 19168))) (.fork (.fork (.tip 3600) (.tip 16176)) (.fork (.tip
    9776) (.tip 22160)))) (.fork (.fork (.fork (.fork (.tip 2016) (.tip 26752)) (.tip 14480)) (.fork
    (.tip 8321) (.tip 20688))) (.fork (.fork (.tip 5152) (.tip 17728)) (.fork (.tip 11360) (.tip
    23633))))) (.fork (.fork (.fork (.fork (.fork (.tip 1120) (.tip 25921)) (.tip 13664)) (.fork
    (.tip 7616) (.tip 19936))) (.fork (.fork (.tip 4368) (.tip 16976)) (.fork (.tip 10576) (.tip
    22881)))) (.fork (.fork (.fork (.tip 2817) (.tip 15328)) (.fork (.tip 9024) (.tip 21409)))
    (.fork (.fork (.tip 5888) (.tip 18417)) (.fork (.tip 12160) (.tip 24401)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 720) (.tip 25585)) (.tip 13280)) (.fork (.tip 7184) (.tip
    19520))) (.fork (.fork (.tip 3984) (.tip 16592)) (.fork (.tip 10176) (.tip 22528)))) (.fork
    (.fork (.fork (.tip 2417) (.tip 14929)) (.fork (.tip 8688) (.tip 21072))) (.fork (.fork (.tip
    5488) (.tip 18080)) (.fork (.tip 11808) (.tip 24032))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 1584) (.tip 26320)) (.tip 14064)) (.fork (.tip 7968) (.tip 20305))) (.fork (.fork (.tip
    4753) (.tip 17344)) (.fork (.tip 10961) (.tip 23248)))) (.fork (.fork (.fork (.tip 3184) (.tip
    15745)) (.fork (.tip 9392) (.tip 21808))) (.fork (.fork (.tip 6304) (.tip 18800)) (.fork (.tip
    12512) (.tip 24768)))))))))))) σ)
  numSlots := 2230
  kept := Store.get step27Kept
  numPivots := 898
  pivot := Store.get step27Pivots
  role σ := readRole (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 1) (.tip 2006)) (.tip 1439)) (.fork (.tip 324) (.tip 942))) (.fork
    (.fork (.tip 2455) (.tip 2135)) (.fork (.tip 2143) (.tip 736)))) (.fork (.fork (.fork (.fork
    (.tip 1051) (.tip 2483)) (.tip 838)) (.fork (.tip 662) (.tip 628))) (.fork (.fork (.tip 261)
    (.tip 1471)) (.fork (.tip 612) (.tip 1112))))) (.fork (.fork (.fork (.fork (.fork (.tip 2231)
    (.tip 1000)) (.tip 791)) (.fork (.tip 1672) (.tip 898))) (.fork (.fork (.tip 2075) (.tip 1178))
    (.fork (.tip 874) (.tip 1107)))) (.fork (.fork (.fork (.tip 377) (.tip 2542)) (.fork (.tip 2675)
    (.tip 730))) (.fork (.fork (.tip 322) (.tip 560)) (.fork (.tip 832) (.tip 1194)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 107) (.tip 455)) (.tip 711)) (.fork (.tip 348) (.tip
    521))) (.fork (.fork (.tip 2372) (.tip 2531)) (.fork (.tip 1127) (.tip 1354)))) (.fork (.fork
    (.fork (.fork (.tip 248) (.tip 1281)) (.tip 801)) (.fork (.tip 2105) (.tip 301))) (.fork (.fork
    (.tip 866) (.tip 1229)) (.fork (.tip 2666) (.tip 1447))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 1285) (.tip 1227)) (.tip 1532)) (.fork (.tip 10) (.tip 984))) (.fork (.fork (.tip 2114)
    (.tip 1304)) (.fork (.tip 1717) (.tip 1124)))) (.fork (.fork (.fork (.tip 2350) (.tip 2014))
    (.fork (.tip 1714) (.tip 2236))) (.fork (.fork (.tip 1286) (.tip 924)) (.fork (.tip 1330) (.tip
    1366))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 6) (.tip 310)) (.tip 749))
    (.fork (.tip 1828) (.tip 954))) (.fork (.fork (.tip 1904) (.tip 802)) (.fork (.tip 1436) (.tip
    1043)))) (.fork (.fork (.fork (.fork (.tip 114) (.tip 2168)) (.tip 242)) (.fork (.tip 456) (.tip
    992))) (.fork (.fork (.tip 40) (.tip 2470)) (.fork (.tip 621) (.tip 1226))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 731) (.tip 587)) (.tip 371)) (.fork (.tip 414) (.tip 1036))) (.fork
    (.fork (.tip 2354) (.tip 2506)) (.fork (.tip 585) (.tip 1125)))) (.fork (.fork (.fork (.tip
    2536) (.tip 2123)) (.fork (.tip 1681) (.tip 674))) (.fork (.fork (.tip 1300) (.tip 1736)) (.fork
    (.tip 2009) (.tip 1206)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 241) (.tip 1970))
    (.tip 717)) (.fork (.tip 1384) (.tip 963))) (.fork (.fork (.tip 770) (.tip 861)) (.fork (.tip
    2449) (.tip 334)))) (.fork (.fork (.fork (.fork (.tip 44) (.tip 1290)) (.tip 407)) (.fork (.tip
    1295) (.tip 149))) (.fork (.fork (.tip 137) (.tip 1514)) (.fork (.tip 539) (.tip 1173)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 84) (.tip 1954)) (.tip 208)) (.fork (.tip 265) (.tip
    1795))) (.fork (.fork (.tip 923) (.tip 1972)) (.fork (.tip 272) (.tip 1134)))) (.fork (.fork
    (.fork (.tip 859) (.tip 2144)) (.fork (.tip 2515) (.tip 1805))) (.fork (.fork (.tip 1772) (.tip
    933)) (.fork (.tip 1160) (.tip 1744)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 2552) (.tip 1274)) (.tip 205)) (.fork (.tip 336) (.tip 806))) (.fork (.fork (.tip
    2594) (.tip 892)) (.fork (.tip 2444) (.tip 740)))) (.fork (.fork (.fork (.fork (.tip 509) (.tip
    1266)) (.tip 503)) (.fork (.tip 940) (.tip 634))) (.fork (.fork (.tip 37) (.tip 1930)) (.fork
    (.tip 646) (.tip 1140))))) (.fork (.fork (.fork (.fork (.fork (.tip 1541) (.tip 1952)) (.tip
    1492)) (.fork (.tip 608) (.tip 2423))) (.fork (.fork (.tip 240) (.tip 1931)) (.fork (.tip 1462)
    (.tip 2348)))) (.fork (.fork (.fork (.tip 1957) (.tip 410)) (.fork (.tip 1778) (.tip 2668)))
    (.fork (.fork (.tip 1192) (.tip 1030)) (.fork (.tip 886) (.tip 1657)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 403) (.tip 458)) (.tip 1391)) (.fork (.tip 188) (.tip 1816))) (.fork
    (.fork (.tip 2096) (.tip 1501)) (.fork (.tip 2183) (.tip 1937)))) (.fork (.fork (.fork (.fork
    (.tip 150) (.tip 1586)) (.tip 706)) (.fork (.tip 2513) (.tip 1250))) (.fork (.fork (.tip 115)
    (.tip 622)) (.fork (.tip 280) (.tip 1079))))) (.fork (.fork (.fork (.fork (.fork (.tip 75) (.tip
    755)) (.tip 689)) (.fork (.tip 429) (.tip 987))) (.fork (.fork (.tip 2405) (.tip 1222)) (.fork
    (.tip 775) (.tip 1313)))) (.fork (.fork (.fork (.tip 1763) (.tip 2090)) (.fork (.tip 501) (.tip
    1217))) (.fork (.fork (.tip 1594) (.tip 2336)) (.fork (.tip 690) (.tip 2612))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 15) (.tip 751)) (.tip 1684)) (.fork (.tip 656) (.tip
    1144))) (.fork (.fork (.tip 1294) (.tip 849)) (.fork (.tip 971) (.tip 1083)))) (.fork (.fork
    (.fork (.fork (.tip 142) (.tip 2368)) (.tip 500)) (.fork (.tip 2446) (.tip 32))) (.fork (.fork
    (.tip 1382) (.tip 286)) (.fork (.tip 650) (.tip 1646))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 2431) (.tip 853)) (.tip 793)) (.fork (.tip 420) (.tip 1634))) (.fork (.fork (.tip 899)
    (.tip 876)) (.fork (.tip 643) (.tip 1255)))) (.fork (.fork (.fork (.tip 257) (.tip 813)) (.fork
    (.tip 200) (.tip 1645))) (.fork (.fork (.tip 2219) (.tip 2152)) (.fork (.tip 2320) (.tip
    821)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 239) (.tip 2032)) (.tip 726)) (.fork
    (.tip 372) (.tip 1109))) (.fork (.fork (.tip 2021) (.tip 1129)) (.fork (.tip 2630) (.tip
    1357)))) (.fork (.fork (.fork (.tip 406) (.tip 1018)) (.fork (.tip 773) (.tip 1715))) (.fork
    (.fork (.tip 523) (.tip 719)) (.fork (.tip 660) (.tip 1163))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 96) (.tip 1319)) (.tip 777)) (.fork (.tip 196) (.tip 1008))) (.fork (.fork (.tip
    358) (.tip 888)) (.fork (.tip 776) (.tip 1137)))) (.fork (.fork (.fork (.tip 192) (.tip 2197))
    (.fork (.tip 274) (.tip 2479))) (.fork (.fork (.tip 2599) (.tip 1240)) (.fork (.tip 696) (.tip
    1414))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 3) (.tip
    1781)) (.tip 705)) (.fork (.tip 327) (.tip 1033))) (.fork (.fork (.tip 1832) (.tip 1783)) (.fork
    (.tip 525) (.tip 349)))) (.fork (.fork (.fork (.fork (.tip 1691) (.tip 1254)) (.tip 74)) (.fork
    (.tip 233) (.tip 2281))) (.fork (.fork (.tip 267) (.tip 897)) (.fork (.tip 1559) (.tip 815)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 54) (.tip 1951)) (.tip 1724)) (.fork (.tip 1387) (.tip
    1034))) (.fork (.fork (.tip 237) (.tip 1024)) (.fork (.tip 2342) (.tip 1113)))) (.fork (.fork
    (.fork (.tip 2066) (.tip 2255)) (.fork (.tip 1549) (.tip 1035))) (.fork (.fork (.tip 769) (.tip
    2018)) (.fork (.tip 663) (.tip 1157)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 27)
    (.tip 1187)) (.tip 2120)) (.fork (.tip 360) (.tip 1625))) (.fork (.fork (.tip 983) (.tip 1984))
    (.fork (.tip 2176) (.tip 1089)))) (.fork (.fork (.fork (.fork (.tip 141) (.tip 1284)) (.tip
    416)) (.fork (.tip 1600) (.tip 266))) (.fork (.fork (.tip 1856) (.tip 906)) (.fork (.tip 784)
    (.tip 1164))))) (.fork (.fork (.fork (.fork (.fork (.tip 2432) (.tip 394)) (.tip 2012)) (.fork
    (.tip 31) (.tip 1792))) (.fork (.fork (.tip 2170) (.tip 1786)) (.fork (.tip 2546) (.tip 1128))))
    (.fork (.fork (.fork (.tip 2416) (.tip 1612)) (.fork (.tip 495) (.tip 2362))) (.fork (.fork
    (.tip 1118) (.tip 2504)) (.fork (.tip 2501) (.tip 1154))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 106) (.tip 1661)) (.tip 1870)) (.fork (.tip 1909) (.tip 2327))) (.fork
    (.fork (.tip 219) (.tip 843)) (.fork (.tip 540) (.tip 1804)))) (.fork (.fork (.fork (.fork (.tip
    123) (.tip 757)) (.tip 499)) (.fork (.tip 1999) (.tip 1020))) (.fork (.fork (.tip 17) (.tip
    2521)) (.fork (.tip 624) (.tip 1151))))) (.fork (.fork (.fork (.fork (.fork (.tip 57) (.tip
    851)) (.tip 1688)) (.fork (.tip 935) (.tip 2386))) (.fork (.fork (.tip 1765) (.tip 2579)) (.fork
    (.tip 1289) (.tip 1976)))) (.fork (.fork (.fork (.tip 941) (.tip 2488)) (.fork (.tip 483) (.tip
    2401))) (.fork (.fork (.tip 1303) (.tip 1738)) (.fork (.tip 370) (.tip 2549)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 112) (.tip 2215)) (.tip 2474)) (.fork (.tip 872) (.tip 2128)))
    (.fork (.fork (.tip 2393) (.tip 864)) (.fork (.tip 308) (.tip 572)))) (.fork (.fork (.fork
    (.fork (.tip 658) (.tip 2656)) (.tip 709)) (.fork (.tip 1067) (.tip 1026))) (.fork (.fork (.tip
    118) (.tip 626)) (.fork (.tip 654) (.tip 1179))))) (.fork (.fork (.fork (.fork (.fork (.tip 90)
    (.tip 884)) (.tip 92)) (.fork (.tip 441) (.tip 442))) (.fork (.fork (.tip 977) (.tip 1283))
    (.fork (.tip 2186) (.tip 743)))) (.fork (.fork (.fork (.tip 189) (.tip 488)) (.fork (.tip 2461)
    (.tip 2417))) (.fork (.fork (.tip 1996) (.tip 939)) (.fork (.tip 746) (.tip 314)))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2140) (.tip 185)) (.tip 325)) (.fork
    (.tip 611) (.tip 1058))) (.fork (.fork (.tip 210) (.tip 2146)) (.fork (.tip 1435) (.tip 1801))))
    (.fork (.fork (.fork (.fork (.tip 2657) (.tip 1616)) (.tip 1609)) (.fork (.tip 453) (.tip
    1793))) (.fork (.fork (.tip 35) (.tip 716)) (.fork (.tip 1102) (.tip 1143))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 589) (.tip 1276)) (.tip 1675)) (.fork (.tip 402) (.tip 1766))) (.fork
    (.fork (.tip 319) (.tip 1622)) (.fork (.tip 1529) (.tip 1891)))) (.fork (.fork (.fork (.tip
    1019) (.tip 1340)) (.fork (.tip 1070) (.tip 1642))) (.fork (.fork (.tip 1148) (.tip 2654))
    (.fork (.tip 1324) (.tip 2212)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1375) (.tip
    22)) (.tip 617)) (.fork (.tip 931) (.tip 296))) (.fork (.fork (.tip 2434) (.tip 1441)) (.fork
    (.tip 2486) (.tip 2080)))) (.fork (.fork (.fork (.fork (.tip 58) (.tip 1667)) (.tip 182)) (.fork
    (.tip 468) (.tip 217))) (.fork (.fork (.tip 53) (.tip 340)) (.fork (.tip 645) (.tip 1220)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 655) (.tip 1946)) (.tip 1925)) (.fork (.tip 262) (.tip
    999))) (.fork (.fork (.tip 1297) (.tip 1508)) (.fork (.tip 1322) (.tip 2402)))) (.fork (.fork
    (.fork (.tip 1759) (.tip 2015)) (.fork (.tip 507) (.tip 2414))) (.fork (.fork (.tip 312) (.tip
    2023)) (.fork (.tip 2639) (.tip 1369))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 130) (.tip 1212)) (.tip 1538)) (.fork (.tip 526) (.tip 139))) (.fork (.fork (.tip 1499)
    (.tip 2530)) (.fork (.tip 1204) (.tip 1184)))) (.fork (.fork (.fork (.fork (.tip 132) (.tip
    1278)) (.tip 795)) (.fork (.tip 1427) (.tip 299))) (.fork (.fork (.tip 862) (.tip 2672)) (.fork
    (.tip 1921) (.tip 2561))))) (.fork (.fork (.fork (.fork (.fork (.tip 66) (.tip 1979)) (.tip
    1495)) (.fork (.tip 152) (.tip 976))) (.fork (.fork (.tip 2582) (.tip 2257)) (.fork (.tip 1777)
    (.tip 2650)))) (.fork (.fork (.fork (.tip 177) (.tip 1046)) (.fork (.tip 1312) (.tip 1888)))
    (.fork (.fork (.tip 2345) (.tip 422)) (.fork (.tip 2117) (.tip 2585)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 1669) (.tip 1221)) (.tip 735)) (.fork (.tip 381) (.tip 975))) (.fork
    (.fork (.tip 968) (.tip 1130)) (.fork (.tip 1301) (.tip 811)))) (.fork (.fork (.fork (.tip 1379)
    (.tip 1468)) (.fork (.tip 1069) (.tip 2081))) (.fork (.fork (.tip 362) (.tip 559)) (.fork (.tip
    541) (.tip 1185))))) (.fork (.fork (.fork (.fork (.fork (.tip 175) (.tip 2456)) (.tip 479))
    (.fork (.tip 450) (.tip 980))) (.fork (.fork (.tip 356) (.tip 891)) (.fork (.tip 1190) (.tip
    1945)))) (.fork (.fork (.fork (.tip 1358) (.tip 575)) (.fork (.tip 1883) (.tip 1068))) (.fork
    (.fork (.tip 2042) (.tip 1142)) (.fork (.tip 1438) (.tip 745)))))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 13) (.tip 1273)) (.tip 694)) (.fork (.tip
    2459) (.tip 436))) (.fork (.fork (.tip 198) (.tip 494)) (.fork (.tip 519) (.tip 991)))) (.fork
    (.fork (.fork (.fork (.tip 1052) (.tip 1248)) (.tip 839)) (.fork (.tip 1063) (.tip 631))) (.fork
    (.fork (.tip 264) (.tip 2626)) (.fork (.tip 1558) (.tip 814))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 1115) (.tip 824)) (.tip 1723)) (.fork (.tip 607) (.tip 2044))) (.fork (.fork (.tip
    2557) (.tip 2150)) (.fork (.tip 579) (.tip 1111)))) (.fork (.fork (.fork (.tip 2065) (.tip
    1838)) (.fork (.tip 1463) (.tip 1039))) (.fork (.fork (.tip 323) (.tip 2017)) (.fork (.tip 1012)
    (.tip 1156)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 238) (.tip 997)) (.tip 2119))
    (.fork (.tip 354) (.tip 1624))) (.fork (.fork (.tip 2086) (.tip 855)) (.fork (.tip 2485) (.tip
    1253)))) (.fork (.fork (.fork (.fork (.tip 97) (.tip 827)) (.tip 283)) (.fork (.tip 2512) (.tip
    302))) (.fork (.fork (.tip 2602) (.tip 166)) (.fork (.tip 633) (.tip 1161))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 913) (.tip 1454)) (.tip 581)) (.fork (.tip 23) (.tip 902))) (.fork
    (.fork (.tip 2375) (.tip 1307)) (.fork (.tip 2545) (.tip 1211)))) (.fork (.fork (.fork (.tip
    601) (.tip 1726)) (.fork (.tip 2095) (.tip 728))) (.fork (.fork (.tip 297) (.tip 2503)) (.fork
    (.tip 2500) (.tip 2429))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 52) (.tip
    313)) (.tip 2563)) (.fork (.tip 2050) (.tip 2326))) (.fork (.fork (.tip 2527) (.tip 1064))
    (.fork (.tip 537) (.tip 1249)))) (.fork (.fork (.fork (.fork (.tip 352) (.tip 2036)) (.tip
    1174)) (.fork (.tip 677) (.tip 1799))) (.fork (.fork (.tip 41) (.tip 2260)) (.fork (.tip 235)
    (.tip 1028))))) (.fork (.fork (.fork (.fork (.fork (.tip 1940) (.tip 850)) (.tip 1687)) (.fork
    (.tip 934) (.tip 809))) (.fork (.fork (.tip 251) (.tip 2578)) (.fork (.tip 588) (.tip 1892))))
    (.fork (.fork (.fork (.tip 1459) (.tip 2126)) (.fork (.tip 1682) (.tip 2203))) (.fork (.fork
    (.tip 285) (.tip 2690)) (.fork (.tip 1327) (.tip 820)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 36) (.tip 1873)) (.tip 2306)) (.fork (.tip 1385) (.tip 845))) (.fork (.fork (.tip
    664) (.tip 1352)) (.fork (.tip 1643) (.tip 335)))) (.fork (.fork (.fork (.fork (.tip 59) (.tip
    1293)) (.tip 1895)) (.fork (.tip 2665) (.tip 524))) (.fork (.fork (.tip 148) (.tip 653)) (.fork
    (.tip 651) (.tip 2237))))) (.fork (.fork (.fork (.fork (.fork (.tip 87) (.tip 1955)) (.tip 209))
    (.fork (.tip 529) (.tip 2078))) (.fork (.fork (.tip 355) (.tip 1223)) (.fork (.tip 2185) (.tip
    908)))) (.fork (.fork (.fork (.tip 1057) (.tip 2299)) (.fork (.tip 2516) (.tip 2132))) (.fork
    (.fork (.tip 1730) (.tip 289)) (.fork (.tip 1564) (.tip 1745)))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 593) (.tip 452)) (.tip 701)) (.fork (.tip 695) (.tip 945)))
    (.fork (.fork (.tip 2627) (.tip 1618)) (.fork (.tip 1009) (.tip 890)))) (.fork (.fork (.fork
    (.fork (.tip 1054) (.tip 2167)) (.tip 857)) (.fork (.tip 1199) (.tip 1933))) (.fork (.fork (.tip
    34) (.tip 1472)) (.fork (.tip 475) (.tip 388))))) (.fork (.fork (.fork (.fork (.fork (.tip 1864)
    (.tip 1159)) (.tip 750)) (.fork (.tip 396) (.tip 569))) (.fork (.fork (.tip 604) (.tip 1621))
    (.fork (.tip 1207) (.tip 1988)))) (.fork (.fork (.fork (.tip 168) (.tip 2210)) (.fork (.tip
    2674) (.tip 620))) (.fork (.fork (.tip 1696) (.tip 1031)) (.fork (.tip 669) (.tip 1200))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1894) (.tip 46)) (.tip 616)) (.fork (.tip 191)
    (.tip 1817))) (.fork (.fork (.tip 2297) (.tip 1502)) (.fork (.tip 2296) (.tip 1095)))) (.fork
    (.fork (.fork (.fork (.tip 145) (.tip 1666)) (.tip 433)) (.fork (.tip 1066) (.tip 158))) (.fork
    (.fork (.tip 116) (.tip 909)) (.fork (.tip 642) (.tip 1346))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 81) (.tip 2693)) (.tip 1924)) (.fork (.tip 154) (.tip 993))) (.fork (.fork (.tip
    252) (.tip 1507)) (.fork (.tip 2615) (.tip 1131)))) (.fork (.fork (.fork (.tip 1756) (.tip
    1814)) (.fork (.tip 2093) (.tip 2363))) (.fork (.fork (.tip 309) (.tip 1576)) (.fork (.tip 848)
    (.tip 1265))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 14) (.tip 2324)) (.tip
    1537)) (.fork (.tip 412) (.tip 295))) (.fork (.fork (.tip 1343) (.tip 962)) (.fork (.tip 1238)
    (.tip 1183)))) (.fork (.fork (.fork (.fork (.tip 129) (.tip 2369)) (.tip 789)) (.fork (.tip
    2687) (.tip 298))) (.fork (.fork (.tip 2659) (.tip 1135)) (.fork (.tip 476) (.tip 1149)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 63) (.tip 854)) (.tip 1531)) (.fork (.tip 151) (.tip
    724))) (.fork (.fork (.tip 1591) (.tip 879)) (.fork (.tip 1552) (.tip 2267)))) (.fork (.fork
    (.fork (.tip 260) (.tip 816)) (.fork (.tip 2002) (.tip 1056))) (.fork (.fork (.tip 294) (.tip
    562)) (.fork (.tip 681) (.tip 1519)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 401)
    (.tip 2216)) (.tip 732)) (.fork (.tip 378) (.tip 1882))) (.fork (.fork (.tip 2089) (.tip 867))
    (.fork (.tip 1547) (.tip 1397)))) (.fork (.fork (.fork (.tip 1378) (.tip 1126)) (.fork (.tip
    947) (.tip 2243))) (.fork (.fork (.tip 361) (.tip 1055)) (.fork (.tip 883) (.tip 1582)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 99) (.tip 463)) (.tip 478)) (.fork (.tip 415) (.tip
    1106))) (.fork (.fork (.tip 258) (.tip 1510)) (.fork (.tip 1208) (.tip 1360)))) (.fork (.fork
    (.fork (.tip 1649) (.tip 818)) (.fork (.tip 2153) (.tip 1065))) (.fork (.fork (.tip 321) (.tip
    293)) (.fork (.tip 1606) (.tip 2147))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 2551) (.tip 1562)) (.tip 700)) (.fork (.tip 2312) (.tip 1085))) (.fork
    (.fork (.tip 2593) (.tip 834)) (.fork (.tip 528) (.tip 739)))) (.fork (.fork (.fork (.fork (.tip
    1298) (.tip 1260)) (.tip 131)) (.fork (.tip 1198) (.tip 484))) (.fork (.fork (.tip 79) (.tip
    1789)) (.fork (.tip 830) (.tip 2083))))) (.fork (.fork (.fork (.fork (.fork (.tip 1540) (.tip
    1585)) (.tip 747)) (.fork (.tip 1388) (.tip 1630))) (.fork (.fork (.tip 2420) (.tip 1790))
    (.fork (.tip 1528) (.tip 1855)))) (.fork (.fork (.fork (.tip 1820) (.tip 2597)) (.fork (.tip
    1550) (.tip 1939))) (.fork (.fork (.tip 1061) (.tip 2684)) (.fork (.tip 1486) (.tip 1262))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 110) (.tip 457)) (.tip 1334)) (.fork (.tip 176)
    (.tip 344))) (.fork (.fork (.tip 986) (.tip 1216)) (.fork (.tip 2356) (.tip 1640)))) (.fork
    (.fork (.fork (.fork (.tip 144) (.tip 466)) (.tip 704)) (.fork (.tip 465) (.tip 1147))) (.fork
    (.fork (.tip 2603) (.tip 1136)) (.fork (.tip 782) (.tip 577))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 914) (.tip 1877)) (.tip 796)) (.fork (.tip 88) (.tip 2282))) (.fork (.fork (.tip
    2404) (.tip 2041)) (.fork (.tip 2614) (.tip 1445)))) (.fork (.fork (.fork (.tip 602) (.tip
    2510)) (.fork (.tip 498) (.tip 2413))) (.fork (.fork (.tip 1865) (.tip 930)) (.fork (.tip 2621)
    (.tip 2611))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 12) (.tip 580)) (.tip
    1871)) (.fork (.tip 1910) (.tip 957))) (.fork (.fork (.tip 1477) (.tip 846)) (.fork (.tip 546)
    (.tip 2056)))) (.fork (.fork (.fork (.fork (.tip 244) (.tip 1269)) (.tip 2576)) (.fork (.tip
    462) (.tip 1023))) (.fork (.fork (.tip 1381) (.tip 1081)) (.fork (.tip 649) (.tip 1258)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 761) (.tip 2162)) (.tip 1337)) (.fork (.tip 19) (.tip
    2387))) (.fork (.fork (.tip 563) (.tip 2303)) (.fork (.tip 2099) (.tip 2266)))) (.fork (.fork
    (.fork (.tip 2410) (.tip 1214)) (.fork (.tip 486) (.tip 1050))) (.fork (.fork (.tip 1306) (.tip
    1739)) (.fork (.tip 2116) (.tip 2180)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 172)
    (.tip 1453)) (.tip 2435)) (.fork (.tip 2173) (.tip 969))) (.fork (.fork (.tip 2525) (.tip 2077))
    (.fork (.tip 383) (.tip 1648)))) (.fork (.fork (.fork (.tip 224) (.tip 254)) (.fork (.tip 471)
    (.tip 1351))) (.fork (.fork (.tip 119) (.tip 718)) (.fork (.tip 657) (.tip 1182))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 1048) (.tip 2560)) (.tip 547)) (.fork (.tip 121) (.tip 445)))
    (.fork (.fork (.tip 255) (.tip 2218)) (.fork (.tip 609) (.tip 2107)))) (.fork (.fork (.fork
    (.tip 1355) (.tip 1706)) (.fork (.tip 510) (.tip 2537))) (.fork (.fork (.tip 1597) (.tip 973))
    (.fork (.tip 544) (.tip 1270)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 2141) (.tip 206)) (.tip 482)) (.fork (.tip 2570) (.tip 2558))) (.fork (.fork (.tip 2207)
    (.tip 376)) (.fork (.tip 534) (.tip 1802)))) (.fork (.fork (.fork (.fork (.tip 178) (.tip 2030))
    (.tip 786)) (.fork (.tip 1426) (.tip 737))) (.fork (.fork (.tip 38) (.tip 1345)) (.fork (.tip
    1103) (.tip 490))))) (.fork (.fork (.fork (.fork (.fork (.tip 1282) (.tip 1277)) (.tip 644))
    (.fork (.tip 408) (.tip 767))) (.fork (.fork (.tip 520) (.tip 1076)) (.fork (.tip 877) (.tip
    1975)))) (.fork (.fork (.fork (.tip 1958) (.tip 810)) (.fork (.tip 1718) (.tip 1044))) (.fork
    (.fork (.tip 1546) (.tip 1735)) (.fork (.tip 2008) (.tip 2213)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 1376) (.tip 47)) (.tip 714)) (.fork (.tip 363) (.tip 1627))) (.fork (.fork
    (.tip 228) (.tip 2467)) (.fork (.tip 2476) (.tip 1098)))) (.fork (.fork (.fork (.fork (.tip 43)
    (.tip 497)) (.tip 599)) (.fork (.tip 1601) (.tip 218))) (.fork (.fork (.tip 136) (.tip 1513))
    (.fork (.tip 785) (.tip 1170))))) (.fork (.fork (.fork (.fork (.fork (.tip 916) (.tip 1239))
    (.tip 1364)) (.fork (.tip 435) (.tip 1885))) (.fork (.fork (.tip 922) (.tip 590)) (.fork (.tip
    778) (.tip 2365)))) (.fork (.fork (.fork (.tip 1543) (.tip 2554)) (.fork (.tip 1580) (.tip
    2425))) (.fork (.fork (.tip 1862) (.tip 2311)) (.fork (.tip 787) (.tip 1978))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 21) (.tip 752)) (.tip 1489)) (.fork (.tip 342) (.tip
    2156))) (.fork (.fork (.tip 2195) (.tip 841)) (.fork (.tip 552) (.tip 1086)))) (.fork (.fork
    (.fork (.fork (.tip 353) (.tip 758)) (.tip 798)) (.fork (.tip 2104) (.tip 155))) (.fork (.fork
    (.tip 863) (.tip 903)) (.fork (.tip 1922) (.tip 1158))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 1898) (.tip 220)) (.tip 1496)) (.fork (.tip 29) (.tip 2645))) (.fork (.fork (.tip 2113)
    (.tip 1729)) (.fork (.tip 2308) (.tip 487)))) (.fork (.fork (.fork (.tip 2227) (.tip 2380))
    (.fork (.tip 2003) (.tip 982))) (.fork (.fork (.tip 1907) (.tip 2407)) (.fork (.tip 2321) (.tip
    2284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1588) (.tip 823)) (.tip 738)) (.fork
    (.tip 387) (.tip 2288))) (.fork (.fork (.tip 2072) (.tip 2149)) (.fork (.tip 576) (.tip 1444))))
    (.fork (.fork (.fork (.tip 511) (.tip 1927)) (.fork (.tip 2251) (.tip 1029))) (.fork (.fork
    (.tip 95) (.tip 2057)) (.fork (.tip 1166) (.tip 1406))))) (.fork (.fork (.fork (.fork (.fork
    (.tip 763) (.tip 2482)) (.tip 545)) (.fork (.tip 230) (.tip 1636))) (.fork (.fork (.tip 76)
    (.tip 894)) (.fork (.tip 367) (.tip 893)))) (.fork (.fork (.fork (.tip 2519) (.tip 1342)) (.fork
    (.tip 513) (.tip 1071))) (.fork (.fork (.tip 2600) (.tip 1246)) (.fork (.tip 702) (.tip
    1484))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 0) (.tip 1487)) (.tip 836)) (.fork (.tip 2129) (.tip 805))) (.fork (.fork (.tip 195) (.tip
    1498)) (.fork (.tip 516) (.tip 1077)))) (.fork (.fork (.fork (.fork (.tip 2179) (.tip 1245))
    (.tip 1604)) (.fork (.tip 2092) (.tip 1014))) (.fork (.fork (.tip 77) (.tip 2222)) (.fork (.tip
    368) (.tip 1091))))) (.fork (.fork (.fork (.fork (.fork (.tip 51) (.tip 847)) (.tip 1526))
    (.fork (.tip 794) (.tip 2335))) (.fork (.fork (.tip 234) (.tip 1987)) (.fork (.tip 1481) (.tip
    742)))) (.fork (.fork (.fork (.tip 512) (.tip 804)) (.fork (.tip 418) (.tip 1032))) (.fork
    (.fork (.tip 113) (.tip 1235)) (.fork (.tip 2651) (.tip 2471)))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 24) (.tip 1271)) (.tip 1490)) (.fork (.tip 351) (.tip 1145))) (.fork (.fork
    (.tip 2642) (.tip 2071)) (.fork (.tip 555) (.tip 713)))) (.fork (.fork (.fork (.fork (.tip 138)
    (.tip 395)) (.tip 1697)) (.fork (.tip 2249) (.tip 104))) (.fork (.fork (.tip 926) (.tip 1082))
    (.fork (.tip 630) (.tip 2134))))) (.fork (.fork (.fork (.fork (.fork (.tip 72) (.tip 316)) (.tip
    641)) (.fork (.tip 65) (.tip 2644))) (.fork (.fork (.tip 2633) (.tip 1843)) (.fork (.tip 600)
    (.tip 1705)))) (.fork (.fork (.fork (.tip 514) (.tip 1751)) (.fork (.tip 2663) (.tip 985)))
    (.fork (.fork (.tip 868) (.tip 2408)) (.fork (.tip 2054) (.tip 1520))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 70) (.tip 1450)) (.tip 2177)) (.fork (.tip 1982) (.tip 2102)))
    (.fork (.fork (.tip 216) (.tip 550)) (.fork (.tip 2000) (.tip 385)))) (.fork (.fork (.fork
    (.fork (.tip 117) (.tip 1268)) (.tip 1339)) (.fork (.tip 459) (.tip 1421))) (.fork (.fork (.tip
    2) (.tip 1570)) (.fork (.tip 1720) (.tip 1654))))) (.fork (.fork (.fork (.fork (.fork (.tip 760)
    (.tip 1457)) (.tip 1331)) (.fork (.tip 417) (.tip 2159))) (.fork (.fork (.tip 212) (.tip 2591))
    (.fork (.tip 878) (.tip 1700)))) (.fork (.fork (.fork (.tip 174) (.tip 2230)) (.fork (.tip 2252)
    (.tip 382))) (.fork (.fork (.tip 1768) (.tip 1096)) (.fork (.tip 1390) (.tip 2453)))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 94) (.tip 586)) (.tip 720)) (.fork (.tip 871) (.tip
    895))) (.fork (.fork (.tip 1762) (.tip 1400)) (.fork (.tip 1181) (.tip 125)))) (.fork (.fork
    (.fork (.fork (.tip 4) (.tip 1703)) (.tip 1310)) (.fork (.tip 2273) (.tip 1408))) (.fork (.fork
    (.tip 61) (.tip 912)) (.fork (.tip 557) (.tip 2584))))) (.fork (.fork (.fork (.fork (.fork (.tip
    505) (.tip 1525)) (.tip 91)) (.fork (.tip 438) (.tip 1105))) (.fork (.fork (.tip 667) (.tip
    554)) (.fork (.tip 606) (.tip 2366)))) (.fork (.fork (.fork (.tip 186) (.tip 2555)) (.fork (.tip
    1963) (.tip 1059))) (.fork (.fork (.tip 1420) (.tip 936)) (.fork (.tip 955) (.tip 311))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 337) (.tip 1607)) (.tip 698))
    (.fork (.tip 184) (.tip 437))) (.fork (.fork (.tip 2569) (.tip 1826)) (.fork (.tip 1774) (.tip
    904)))) (.fork (.fork (.fork (.fork (.tip 920) (.tip 2198)) (.tip 1396)) (.fork (.tip 938) (.tip
    485))) (.fork (.fork (.tip 273) (.tip 1093)) (.fork (.tip 2648) (.tip 2084))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 2110) (.tip 1747)) (.tip 2333)) (.fork (.tip 194) (.tip 721))) (.fork
    (.fork (.tip 517) (.tip 1094)) (.fork (.tip 2318) (.tip 2494)))) (.fork (.fork (.fork (.tip
    1835) (.tip 1652)) (.fork (.tip 477) (.tip 1087))) (.fork (.fork (.tip 2047) (.tip 1573)) (.fork
    (.tip 1780) (.tip 1994)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 707) (.tip 391))
    (.tip 1328)) (.fork (.tip 928) (.tip 565))) (.fork (.fork (.tip 2473) (.tip 1399)) (.fork (.tip
    564) (.tip 1092)))) (.fork (.fork (.fork (.fork (.tip 153) (.tip 467)) (.tip 659)) (.fork (.tip
    1429) (.tip 331))) (.fork (.fork (.tip 26) (.tip 380)) (.fork (.tip 614) (.tip 1655))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 78) (.tip 1233)) (.tip 768)) (.fork (.tip 229) (.tip 990)))
    (.fork (.fork (.tip 249) (.tip 1040)) (.fork (.tip 685) (.tip 1913)))) (.fork (.fork (.fork
    (.tip 1900) (.tip 828)) (.fork (.tip 504) (.tip 988))) (.fork (.fork (.tip 1451) (.tip 1237))
    (.fork (.tip 1001) (.tip 2161))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 73)
    (.tip 910)) (.tip 2507)) (.fork (.tip 1100) (.tip 2234))) (.fork (.fork (.tip 1172) (.tip 852))
    (.fork (.tip 1201) (.tip 2683)))) (.fork (.fork (.fork (.fork (.tip 179) (.tip 826)) (.tip 800))
    (.fork (.tip 2317) (.tip 128))) (.fork (.fork (.tip 2245) (.tip 900)) (.fork (.tip 202) (.tip
    2497))))) (.fork (.fork (.fork (.fork (.fork (.tip 2063) (.tip 1810)) (.tip 2279)) (.fork (.tip
    20) (.tip 901))) (.fork (.fork (.tip 1003) (.tip 1808)) (.fork (.tip 1292) (.tip 1535)))) (.fork
    (.fork (.fork (.tip 598) (.tip 2254)) (.fork (.tip 489) (.tip 1053))) (.fork (.fork (.tip 2269)
    (.tip 1742)) (.fork (.tip 1867) (.tip 638)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    45) (.tip 1876)) (.tip 729)) (.fork (.tip 375) (.tip 972))) (.fork (.fork (.tip 2228) (.tip
    1132)) (.fork (.tip 1699) (.tip 1651)))) (.fork (.fork (.fork (.tip 173) (.tip 715)) (.fork
    (.tip 474) (.tip 2204))) (.fork (.fork (.tip 227) (.tip 67)) (.fork (.tip 413) (.tip 1153)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 875) (.tip 1708)) (.tip 548)) (.fork (.tip 447) (.tip
    1796))) (.fork (.fork (.tip 425) (.tip 1402)) (.fork (.tip 686) (.tip 2572)))) (.fork (.fork
    (.fork (.tip 2419) (.tip 389)) (.fork (.tip 421) (.tip 1901))) (.fork (.fork (.tip 2069) (.tip
    290)) (.fork (.tip 1603) (.tip 1186))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip 49) (.tip 451)) (.tip 697)) (.fork (.tip 330) (.tip 1247))) (.fork (.fork
    (.tip 2426) (.tip 1919)) (.fork (.tip 2381) (.tip 170)))) (.fork (.fork (.fork (.fork (.tip 508)
    (.tip 1257)) (.tip 703)) (.fork (.tip 937) (.tip 632))) (.fork (.fork (.tip 270) (.tip 1732))
    (.fork (.tip 615) (.tip 1948))))) (.fork (.fork (.fork (.fork (.fork (.tip 2039) (.tip 2138))
    (.tip 744)) (.fork (.tip 1673) (.tip 2045))) (.fork (.fork (.tip 2353) (.tip 1733)) (.fork (.tip
    1966) (.tip 1116)))) (.fork (.fork (.fork (.tip 551) (.tip 807)) (.fork (.tip 1553) (.tip
    1852))) (.fork (.fork (.tip 279) (.tip 967)) (.fork (.tip 2005) (.tip 1197)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 502) (.tip 998)) (.tip 427)) (.fork (.tip 187) (.tip 2581)))
    (.fork (.fork (.tip 2534) (.tip 2398)) (.fork (.tip 558) (.tip 2689)))) (.fork (.fork (.fork
    (.fork (.tip 98) (.tip 1711)) (.tip 958)) (.fork (.tip 2294) (.tip 305))) (.fork (.fork (.tip
    1879) (.tip 1231)) (.fork (.tip 639) (.tip 493))))) (.fork (.fork (.fork (.fork (.fork (.tip
    2290) (.tip 2033)) (.tip 765)) (.fork (.tip 426) (.tip 2300))) (.fork (.fork (.tip 246) (.tip
    885)) (.fork (.tip 2623) (.tip 2662)))) (.fork (.fork (.fork (.tip 515) (.tip 860)) (.fork (.tip
    2377) (.tip 1985))) (.fork (.fork (.tip 303) (.tip 927)) (.fork (.tip 2011) (.tip 1583)))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 55) (.tip 748)) (.tip 1981)) (.fork (.tip
    2051) (.tip 343))) (.fork (.fork (.tip 2528) (.tip 961)) (.fork (.tip 543) (.tip 1080)))) (.fork
    (.fork (.fork (.fork (.tip 469) (.tip 2390)) (.tip 2641)) (.fork (.tip 2618) (.tip 1108)))
    (.fork (.fork (.tip 83) (.tip 1228)) (.fork (.tip 627) (.tip 1847))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 2344) (.tip 2620)) (.tip 759)) (.fork (.tip 85) (.tip 1633))) (.fork (.fork
    (.tip 683) (.tip 1534)) (.fork (.tip 591) (.tip 2263)))) (.fork (.fork (.fork (.tip 1460) (.tip
    842)) (.fork (.tip 199) (.tip 1411))) (.fork (.fork (.tip 291) (.tip 2020)) (.fork (.tip 2681)
    (.tip 1363)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 39) (.tip 2165)) (.tip 1859))
    (.fork (.tip 369) (.tip 722))) (.fork (.fork (.tip 2509) (.tip 2240)) (.fork (.tip 1318) (.tip
    350)))) (.fork (.fork (.fork (.fork (.tip 181) (.tip 1299)) (.tip 889)) (.fork (.tip 772) (.tip
    1348))) (.fork (.fork (.tip 253) (.tip 341)) (.fork (.tip 1232) (.tip 2462))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 93) (.tip 2518)) (.tip 774)) (.fork (.tip 268) (.tip 1005))) (.fork
    (.fork (.tip 929) (.tip 1567)) (.fork (.tip 365) (.tip 1517)))) (.fork (.fork (.fork (.tip 2101)
    (.tip 1175)) (.fork (.tip 1168) (.tip 2635))) (.fork (.fork (.tip 318) (.tip 1141)) (.fork (.tip
    1565) (.tip 1370)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 2291)
    (.tip 326)) (.tip 1073)) (.fork (.tip 1928) (.tip 2360))) (.fork (.fork (.tip 1903) (.tip 2548))
    (.fork (.tip 1171) (.tip 1042)))) (.fork (.fork (.fork (.fork (.tip 108) (.tip 2035)) (.tip
    404)) (.fork (.tip 535) (.tip 1934))) (.fork (.fork (.tip 7) (.tip 1405)) (.fork (.tip 277)
    (.tip 574))))) (.fork (.fork (.fork (.fork (.fork (.tip 1045) (.tip 584)) (.tip 953)) (.fork
    (.tip 405) (.tip 215))) (.fork (.fork (.tip 605) (.tip 870)) (.fork (.tip 582) (.tip 1119))))
    (.fork (.fork (.fork (.tip 171) (.tip 2371)) (.fork (.tip 364) (.tip 1041))) (.fork (.fork (.tip
    1823) (.tip 1574)) (.fork (.tip 672) (.tip 1203)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 856) (.tip 392)) (.tip 2275)) (.fork (.tip 1424) (.tip 566))) (.fork (.fork (.tip 2477)
    (.tip 1022)) (.fork (.tip 570) (.tip 1853)))) (.fork (.fork (.fork (.fork (.tip 159) (.tip 788))
    (.tip 449)) (.fork (.tip 1478) (.tip 122))) (.fork (.fork (.tip 134) (.tip 2522)) (.fork (.tip
    538) (.tip 1373))))) (.fork (.fork (.fork (.fork (.fork (.tip 2224) (.tip 2678)) (.tip 2191))
    (.fork (.tip 103) (.tip 1002))) (.fork (.fork (.tip 2540) (.tip 1225)) (.fork (.tip 1555) (.tip
    2491)))) (.fork (.fork (.fork (.tip 1960) (.tip 1727)) (.fork (.tip 2609) (.tip 734))) (.fork
    (.fork (.tip 1771) (.tip 533)) (.fork (.tip 1702) (.tip 2567))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 50) (.tip 454)) (.tip 1465)) (.fork (.tip 339) (.tip 518))) (.fork
    (.fork (.tip 1205) (.tip 2399)) (.fork (.tip 2024) (.tip 1474)))) (.fork (.fork (.fork (.fork
    (.tip 247) (.tip 221)) (.tip 1834)) (.fork (.tip 944) (.tip 328))) (.fork (.fork (.tip 917)
    (.tip 379)) (.fork (.tip 781) (.tip 1155))))) (.fork (.fork (.fork (.fork (.fork (.tip 69) (.tip
    1811)) (.tip 1676)) (.fork (.tip 423) (.tip 764))) (.fork (.fork (.tip 1592) (.tip 1760)) (.fork
    (.tip 594) (.tip 2060)))) (.fork (.fork (.fork (.tip 2524) (.tip 819)) (.fork (.tip 1912) (.tip
    2330))) (.fork (.fork (.tip 1769) (.tip 2383)) (.fork (.tip 684) (.tip 2464)))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 530) (.tip 460)) (.tip 1393)) (.fork (.tip 384) (.tip 1241)))
    (.fork (.fork (.tip 231) (.tip 1133)) (.fork (.tip 573) (.tip 1104)))) (.fork (.fork (.fork
    (.tip 661) (.tip 1169)) (.fork (.tip 950) (.tip 1639))) (.fork (.fork (.tip 256) (.tip 1234))
    (.fork (.tip 1123) (.tip 1188))))) (.fork (.fork (.fork (.fork (.fork (.tip 1189) (.tip 464))
    (.tip 481)) (.fork (.tip 1006) (.tip 443))) (.fork (.fork (.tip 670) (.tip 1589)) (.fork (.tip
    880) (.tip 1858)))) (.fork (.fork (.fork (.tip 2629) (.tip 491)) (.fork (.tip 682) (.tip 2206)))
    (.fork (.fork (.tip 1628) (.tip 974)) (.fork (.tip 691) (.tip 1013)))))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 16) (.tip 887)) (.tip 1969))
    (.fork (.tip 347) (.tip 1679))) (.fork (.fork (.tip 201) (.tip 578)) (.fork (.tip 522) (.tip
    169)))) (.fork (.fork (.fork (.fork (.tip 105) (.tip 1251)) (.tip 163)) (.fork (.tip 1195) (.tip
    629))) (.fork (.fork (.tip 278) (.tip 2468)) (.fork (.tip 829) (.tip 1150))))) (.fork (.fork
    (.fork (.fork (.fork (.tip 2489) (.tip 2137)) (.tip 1015)) (.fork (.tip 393) (.tip 978))) (.fork
    (.fork (.tip 2315) (.tip 1505)) (.fork (.tip 2437) (.tip 1110)))) (.fork (.fork (.fork (.tip
    1819) (.tip 2596)) (.fork (.tip 1433) (.tip 1849))) (.fork (.fork (.tip 1693) (.tip 1990))
    (.fork (.tip 1483) (.tip 1261)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 71) (.tip
    1415)) (.tip 1333)) (.fork (.tip 357) (.tip 439))) (.fork (.fork (.tip 1841) (.tip 2074)) (.fork
    (.tip 1469) (.tip 1807)))) (.fork (.fork (.fork (.fork (.tip 245) (.tip 398)) (.tip 164)) (.fork
    (.tip 2293) (.tip 304))) (.fork (.fork (.tip 869) (.tip 287)) (.fork (.tip 636) (.tip 1025)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 595) (.tip 1230)) (.tip 1016)) (.fork (.tip 11) (.tip
    725))) (.fork (.fork (.tip 1417) (.tip 882)) (.fork (.tip 603) (.tip 833)))) (.fork (.fork
    (.fork (.tip 710) (.tip 825)) (.fork (.tip 492) (.tip 1964))) (.fork (.fork (.tip 300) (.tip
    2422)) (.fork (.tip 2543) (.tip 1267))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 9) (.tip 1861)) (.tip 2357)) (.fork (.tip 1685) (.tip 2155))) (.fork (.fork (.tip 1787)
    (.tip 1196)) (.fork (.tip 2636) (.tip 386)))) (.fork (.fork (.fork (.fork (.tip 120) (.tip
    2389)) (.tip 1610)) (.fork (.tip 2617) (.tip 844))) (.fork (.fork (.tip 82) (.tip 2323)) (.fork
    (.tip 1721) (.tip 1973))))) (.fork (.fork (.fork (.fork (.fork (.tip 2062) (.tip 1663)) (.tip
    1336)) (.fork (.tip 470) (.tip 1037))) (.fork (.fork (.tip 680) (.tip 2302)) (.fork (.tip 2098)
    (.tip 2605)))) (.fork (.fork (.fork (.tip 197) (.tip 2396)) (.fork (.tip 124) (.tip 1047)))
    (.fork (.fork (.tip 288) (.tip 921)) (.fork (.tip 2564) (.tip 637)))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip 223) (.tip 2164)) (.tip 1361)) (.fork (.tip 366) (.tip 966))) (.fork
    (.fork (.tip 1193) (.tip 1442)) (.fork (.tip 2450) (.tip 448)))) (.fork (.fork (.fork (.fork
    (.tip 5) (.tip 1296)) (.tip 619)) (.fork (.tip 1430) (.tip 1516))) (.fork (.fork (.tip 62) (.tip
    915)) (.fork (.tip 167) (.tip 1176))))) (.fork (.fork (.fork (.fork (.fork (.tip 1288) (.tip
    1256)) (.tip 771)) (.fork (.tip 157) (.tip 979))) (.fork (.fork (.tip 668) (.tip 1846)) (.fork
    (.tip 424) (.tip 1090)))) (.fork (.fork (.fork (.tip 472) (.tip 1844)) (.fork (.tip 1831) (.tip
    1062))) (.fork (.fork (.tip 1637) (.tip 292)) (.fork (.tip 693) (.tip 2677)))))))) (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 338) (.tip 692)) (.tip 1072)) (.fork (.tip 1162)
    (.tip 948))) (.fork (.fork (.tip 207) (.tip 2200)) (.fork (.tip 1775) (.tip 995)))) (.fork
    (.fork (.fork (.fork (.tip 1394) (.tip 2495)) (.tip 783)) (.fork (.tip 532) (.tip 635))) (.fork
    (.fork (.tip 80) (.tip 1078)) (.fork (.tip 647) (.tip 817))))) (.fork (.fork (.fork (.fork
    (.fork (.tip 2111) (.tip 2606)) (.tip 753)) (.fork (.tip 399) (.tip 140))) (.fork (.fork (.tip
    243) (.tip 1075)) (.fork (.tip 1967) (.tip 2029)))) (.fork (.fork (.fork (.tip 2239) (.tip
    2194)) (.fork (.tip 2309) (.tip 1180))) (.fork (.fork (.tip 2048) (.tip 2359)) (.fork (.tip
    1561) (.tip 1658)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 434) (.tip 2174)) (.tip
    428)) (.fork (.tip 1423) (.tip 2632))) (.fork (.fork (.tip 225) (.tip 858)) (.fork (.tip 567)
    (.tip 1850)))) (.fork (.fork (.fork (.fork (.tip 156) (.tip 496)) (.tip 284)) (.fork (.tip 2201)
    (.tip 332))) (.fork (.fork (.tip 133) (.tip 625)) (.fork (.tip 281) (.tip 1259))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 2341) (.tip 1236)) (.tip 797)) (.fork (.tip 432) (.tip 996)))
    (.fork (.fork (.tip 2539) (.tip 1177)) (.fork (.tip 419) (.tip 2440)))) (.fork (.fork (.fork
    (.tip 183) (.tip 831)) (.fork (.tip 2608) (.tip 2587))) (.fork (.fork (.tip 1595) (.tip 1631))
    (.fork (.tip 688) (.tip 2566))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 18)
    (.tip 1209)) (.tip 2189)) (.fork (.tip 1049) (.tip 960))) (.fork (.fork (.tip 1202) (.tip 2125))
    (.fork (.tip 1577) (.tip 1252)))) (.fork (.fork (.fork (.fork (.tip 143) (.tip 1275)) (.tip
    792)) (.fork (.tip 943) (.tip 101))) (.fork (.fork (.tip 2246) (.tip 1138)) (.fork (.tip 203)
    (.tip 1152))))) (.fork (.fork (.fork (.fork (.fork (.tip 1897) (.tip 2638)) (.tip 762)) (.fork
    (.tip 28) (.tip 1598))) (.fork (.fork (.tip 1004) (.tip 1757)) (.fork (.tip 1010) (.tip 2059))))
    (.fork (.fork (.fork (.tip 2392) (.tip 1813)) (.fork (.tip 803) (.tip 2026))) (.fork (.fork
    (.tip 1906) (.tip 275)) (.fork (.tip 1868) (.tip 1264)))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip 48) (.tip 754)) (.tip 790)) (.fork (.tip 1493) (.tip 2287))) (.fork (.fork (.tip
    2351) (.tip 2347)) (.fork (.tip 1918) (.tip 2329)))) (.fork (.fork (.fork (.tip 409) (.tip
    1412)) (.fork (.tip 949) (.tip 727))) (.fork (.fork (.tip 1060) (.tip 68)) (.fork (.tip 527)
    (.tip 1874))))) (.fork (.fork (.fork (.fork (.fork (.tip 102) (.tip 1709)) (.tip 956)) (.fork
    (.tip 89) (.tip 1011))) (.fork (.fork (.tip 359) (.tip 1403)) (.fork (.tip 1321) (.tip 1784))))
    (.fork (.fork (.fork (.tip 2242) (.tip 1615)) (.fork (.tip 679) (.tip 2480))) (.fork (.fork
    (.tip 2458) (.tip 1243)) (.fork (.tip 699) (.tip 1522))))))))) (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip 1279) (.tip 1325)) (.tip 708)) (.fork (.tip 333) (.tip
    211))) (.fork (.fork (.tip 204) (.tip 837)) (.fork (.tip 531) (.tip 994)))) (.fork (.fork (.fork
    (.fork (.tip 919) (.tip 1263)) (.tip 780)) (.fork (.tip 269) (.tip 1017))) (.fork (.fork (.tip
    236) (.tip 1511)) (.fork (.tip 1120) (.tip 1949))))) (.fork (.fork (.fork (.fork (.fork (.tip
    1117) (.tip 1829)) (.tip 2332)) (.fork (.tip 193) (.tip 568))) (.fork (.fork (.tip 1097) (.tip
    1219)) (.fork (.tip 2225) (.tip 2270)))) (.fork (.fork (.fork (.tip 165) (.tip 905)) (.fork
    (.tip 271) (.tip 1038))) (.fork (.fork (.tip 673) (.tip 918)) (.fork (.tip 666) (.tip 1993))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 30) (.tip 1215)) (.tip 2680)) (.fork (.tip 190)
    (.tip 440))) (.fork (.fork (.tip 2087) (.tip 1021)) (.fork (.tip 561) (.tip 2209)))) (.fork
    (.fork (.fork (.fork (.tip 147) (.tip 1712)) (.tip 1007)) (.fork (.tip 2671) (.tip 1409)))
    (.fork (.fork (.tip 1880) (.tip 1139)) (.fork (.tip 613) (.tip 1167))))) (.fork (.fork (.fork
    (.fork (.fork (.tip 596) (.tip 397)) (.tip 430)) (.fork (.tip 100) (.tip 808))) (.fork (.fork
    (.tip 1690) (.tip 553)) (.fork (.tip 2624) (.tip 1579)))) (.fork (.fork (.fork (.tip 1753) (.tip
    473)) (.fork (.tip 2378) (.tip 733))) (.fork (.fork (.tip 306) (.tip 970)) (.fork (.tip 687)
    (.tip 2692))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip 109) (.tip 1571)) (.tip
    2188)) (.fork (.tip 1099) (.tip 2233))) (.fork (.fork (.tip 222) (.tip 2122)) (.fork (.tip 549)
    (.tip 2131)))) (.fork (.fork (.fork (.fork (.tip 126) (.tip 1272)) (.tip 799)) (.fork (.tip
    2438) (.tip 127))) (.fork (.fork (.tip 276) (.tip 2261)) (.fork (.tip 1121) (.tip 1568)))))
    (.fork (.fork (.fork (.fork (.fork (.tip 60) (.tip 1664)) (.tip 2278)) (.fork (.tip 86) (.tip
    1997))) (.fork (.fork (.tip 766) (.tip 873)) (.fork (.tip 952) (.tip 2264)))) (.fork (.fork
    (.fork (.tip 2314) (.tip 1837)) (.fork (.tip 1165) (.tip 1942))) (.fork (.fork (.tip 2248) (.tip
    1741)) (.fork (.tip 678) (.tip 2338)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip 42)
    (.tip 1218)) (.tip 723)) (.fork (.tip 1523) (.tip 346))) (.fork (.fork (.tip 965) (.tip 665))
    (.fork (.tip 610) (.tip 1694)))) (.fork (.fork (.fork (.tip 162) (.tip 712)) (.fork (.tip 946)
    (.tip 1916))) (.fork (.fork (.tip 226) (.tip 2339)) (.fork (.tip 623) (.tip 2428))))) (.fork
    (.fork (.fork (.fork (.fork (.tip 1291) (.tip 1242)) (.tip 431)) (.fork (.tip 444) (.tip 1886)))
    (.fork (.fork (.tip 779) (.tip 2669)) (.fork (.tip 2647) (.tip 1349)))) (.fork (.fork (.fork
    (.tip 1544) (.tip 1840)) (.fork (.tip 1315) (.tip 1754))) (.fork (.fork (.tip 2068) (.tip 1991))
    (.fork (.tip 373) (.tip 1619)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 25) (.tip 161)) (.tip 160)) (.fork (.tip 2305) (.tip 951))) (.fork (.fork (.tip 213) (.tip
    840)) (.fork (.tip 2686) (.tip 812)))) (.fork (.fork (.fork (.fork (.tip 111) (.tip 1367)) (.tip
    2575)) (.fork (.tip 676) (.tip 1798))) (.fork (.fork (.tip 8) (.tip 2492)) (.fork (.tip 618)
    (.tip 1146))))) (.fork (.fork (.fork (.fork (.fork (.tip 1750) (.tip 1456)) (.tip 756)) (.fork
    (.tip 411) (.tip 2158))) (.fork (.fork (.tip 250) (.tip 2590)) (.fork (.tip 506) (.tip 1122))))
    (.fork (.fork (.fork (.tip 1475) (.tip 2395)) (.fork (.tip 480) (.tip 307))) (.fork (.fork (.tip
    282) (.tip 1678)) (.fork (.tip 675) (.tip 2452)))))) (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip 33) (.tip 583)) (.tip 2276)) (.fork (.tip 932) (.tip 320))) (.fork (.fork (.tip 1822)
    (.tip 2038)) (.fork (.tip 1088) (.tip 1101)))) (.fork (.fork (.fork (.fork (.tip 146) (.tip
    1287)) (.tip 959)) (.fork (.tip 2272) (.tip 571))) (.fork (.fork (.tip 56) (.tip 652)) (.fork
    (.tip 648) (.tip 1889))))) (.fork (.fork (.fork (.fork (.fork (.tip 1280) (.tip 2573)) (.tip
    2192)) (.fork (.tip 232) (.tip 2411))) (.fork (.fork (.tip 1418) (.tip 1027)) (.fork (.tip 1556)
    (.tip 1943)))) (.fork (.fork (.fork (.tip 1961) (.tip 1613)) (.fork (.tip 2441) (.tip 989)))
    (.fork (.fork (.tip 315) (.tip 536)) (.fork (.tip 1748) (.tip 2285))))))) (.fork (.fork (.fork
    (.fork (.fork (.fork (.fork (.tip 400) (.tip 911)) (.tip 1466)) (.fork (.tip 345) (.tip 214)))
    (.fork (.fork (.tip 2533) (.tip 1213)) (.fork (.tip 2182) (.tip 2653)))) (.fork (.fork (.fork
    (.fork (.tip 135) (.tip 317)) (.tip 1670)) (.fork (.tip 2447) (.tip 329))) (.fork (.fork (.tip
    925) (.tip 556)) (.fork (.tip 2660) (.tip 2498))))) (.fork (.fork (.fork (.fork (.fork (.tip
    592) (.tip 1224)) (.tip 640)) (.fork (.tip 64) (.tip 981))) (.fork (.fork (.tip 2374) (.tip
    2258)) (.fork (.tip 597) (.tip 542)))) (.fork (.fork (.fork (.tip 180) (.tip 822)) (.fork (.tip
    1915) (.tip 2027))) (.fork (.fork (.tip 865) (.tip 2384)) (.fork (.tip 2053) (.tip 2465))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.tip 1114) (.tip 461)) (.tip 741)) (.fork (.tip 390)
    (.tip 1244))) (.fork (.fork (.tip 1825) (.tip 1504)) (.fork (.tip 1480) (.tip 907)))) (.fork
    (.fork (.fork (.tip 263) (.tip 1316)) (.fork (.tip 1432) (.tip 1936))) (.fork (.fork (.tip 259)
    (.tip 964)) (.fork (.tip 1210) (.tip 1191))))) (.fork (.fork (.fork (.fork (.fork (.tip 2171)
    (.tip 1372)) (.tip 374)) (.fork (.tip 1309) (.tip 446))) (.fork (.fork (.tip 671) (.tip 2221))
    (.fork (.tip 881) (.tip 2108)))) (.fork (.fork (.fork (.tip 2588) (.tip 1448)) (.fork (.tip
    2443) (.tip 1074))) (.fork (.fork (.tip 896) (.tip 1084)) (.fork (.tip 835) (.tip
    1660)))))))))))) σ)
  rowPairs r := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xf5bae6d19a365d215393adcd8e])) (.tip ([0xf5bae6cdda465ce55483ad8d8e])))
    (.fork (.tip ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6cdda395cd95483b18d8e])))) (.fork
    (.fork (.tip ([0xf5bae6ce5a375cd95463b20d8e])) (.tip ([0xf5bae6ce5a375cd95463b20d8e]))) (.tip
    ([0xf5bae6cdda365ce55483b18d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375d215363b18d8e]))
    (.tip ([0xf5bae6cdda485ce55463ad8d8e]))) (.fork (.tip ([0xf5bae6ce5a375d215463ad8d8e])) (.tip
    ([0xf5bae6cdda395d215363b18d8e])))) (.fork (.fork (.tip ([0xf5bae6cdda365ce55463b20d8e])) (.tip
    ([0xf5bae6ce5a365cdd5483b18d8e]))) (.tip ([0xf5bae6ce5a375d195483ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xf5bae6d19a375d215393ad8d8e])) (.tip ([0xf5bae6cd9a375ce55483b18d8e])))
    (.fork (.tip ([0xf5bae6ce5a375cd95483b18d8e])) (.tip ([0xf5bae6cd9a375ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xf5bae6cdda365d215393b18d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda395cd95463b20d8e]))
    (.tip ([0xf5bae6ce5a375d215463ad8d8e]))) (.tip ([0xf5bae6ce5a365d215463adcd8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda465ce55483ad8d8e])) (.tip ([0xf5bae6cdda485ce55363b18d8e]))) (.tip
    ([0xf5bae6ce5a365d215463adcd8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6cdda395d195483ad8d8e])) (.tip ([0xf5bae6cdda485ce55463ad8d8e]))) (.fork (.tip
    ([0xf5bae6cdda365d215463ae4d8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda395cd95463b20d8e])) (.tip ([0xf5bae6ce5a485cdd5363b18d8e]))) (.tip
    ([0xf5bae6d19a365ce55483adcd8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6d21a375ce55463ad8d8e]))
    (.tip ([0xf5bae6cdda395cd95463b20d8e]))) (.tip ([0xf5bae6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a365d215373b18d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.tip
    ([0xf5bae6ce5a465cdd5483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a485cdd5463ad8d8e])) (.tip ([0xf5bae6cdda485ce55363b18d8e]))) (.fork (.tip
    ([0xf5bae6d21a375ce55463ad8d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6cd9a375d215463ae4d8e]))) (.tip
    ([0xf5bae6ce5a365cdd5483b18d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375d195483ad8d8e]))
    (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip ([0xf5bae6cd9a375d195483ae4d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda365d215393b18d8e])) (.tip ([0xf5bae6ce5a375d215363b18d8e]))) (.tip
    ([0xf5bae6ce5a485cdd5363b18d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6d19a375d215393ad8d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.fork (.tip
    ([0xf5bae6ce5a375d215363b18d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6d21a375ce55463ad8d8e])) (.tip ([0xf5bae6ce5a365d215463adcd8e]))) (.tip
    ([0xf5bae6ce5a375cd95483b18d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375d215363b18d8e]))
    (.tip ([0xf5bae6cd9a375d215463ae4d8e]))) (.fork (.tip ([0xf5bae6cdda395d215463ad8d8e])) (.tip
    ([0xf5bae6cdda485ce55363b18d8e])))) (.fork (.fork (.tip ([0xf5bae6ce5a485cdd5463ad8d8e])) (.tip
    ([0xf5bae6cd9a375ce55483b18d8e]))) (.tip ([0xf5bae6ce5a365d215373b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xf5bae6ce5a465d215373ad8d8e])) (.tip ([0xf5bae6ce5a375d215363b18d8e])))
    (.fork (.tip ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6cd9a375ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xf5bae6d19a375ce55483ad8d8e])) (.tip ([0xf5bae6ce5a485cdd5463ad8d8e]))) (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375d215463ad8d8e]))
    (.tip ([0xf5bae6ce5a485cdd5463ad8d8e]))) (.tip ([0xf5bae6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda465ce55483ad8d8e])) (.tip ([0xf5bae6cdda485ce55363b18d8e]))) (.tip
    ([0xf5bae6cdda395d195483ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6d19a375ce55483ad8d8e])) (.tip ([0xf5bae6ce5a365d215373b18d8e]))) (.fork (.tip
    ([0xf5bae6cd9a375ce55483b18d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6ce5a485cdd5463ad8d8e])) (.tip ([0xf5bae6d21a365ce55373b18d8e]))) (.tip
    ([0xf5bae6d19a375ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a365d215463adcd8e]))
    (.tip ([0xf5bae6cd9a375ce55463b20d8e]))) (.tip ([0xf5bae6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6d19a375ce55483ad8d8e])) (.tip ([0xf5bae6ce5a375d215363b18d8e]))) (.tip
    ([0xf5bae6ce5a365d195483adcd8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6cdda485ce55463ad8d8e])) (.tip ([0xf5bae6cd9a375ce55463b20d8e]))) (.fork (.tip
    ([0xf5bae6d21a375ce55363b18d8e])) (.tip ([0xf5bae6ce5a485cdd5363b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda465d215393ad8d8e])) (.tip ([0xf5bae6cdda395d215363b18d8e]))) (.tip
    ([0xf5bae6d19a365ce55483adcd8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375d215463ad8d8e]))
    (.tip ([0xf5bae6cd9a375ce55463b20d8e]))) (.tip ([0xf5bae6cdda395d195483ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cd9a375ce55483b18d8e])) (.tip ([0xf5bae6d21a365ce55373b18d8e]))) (.tip
    ([0xf5bae6d19a375ce55483ad8d8e])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6d19a365d215393adcd8e])) (.tip ([0xf5bae6cd9a375d215393b18d8e]))) (.fork (.tip
    ([0xf5bae6ce5a365d215463adcd8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6cdda365d215393b18d8e]))) (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a465d215373ad8d8e]))
    (.tip ([0xf5bae6d21a365ce55463adcd8e]))) (.fork (.tip ([0xf5bae6cdda395d195483ad8d8e])) (.tip
    ([0xf5bae6cdda485ce55363b18d8e])))) (.fork (.fork (.tip ([0xf5bae6cdda485ce55463ad8d8e])) (.tip
    ([0xf5bae6cdda395d215363b18d8e]))) (.tip ([0xf5bae6ce5a485cdd5463ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xf5bae6d19a375d215393ad8d8e])) (.tip ([0xf5bae6ce5a485cdd5363b18d8e])))
    (.fork (.tip ([0xf5bae6ce5a365d215463adcd8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xf5bae6ce5a365d215463adcd8e])) (.tip ([0xf5bae6cdda395d215463ad8d8e]))) (.tip
    ([0xf5bae6ce5a365d195483adcd8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda365ce55483b18d8e]))
    (.tip ([0xf5bae6cdda485ce55463ad8d8e]))) (.tip ([0xf5bae6ce5a485cdd5463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda365ce55483b18d8e])) (.tip ([0xf5bae6cdda485ce55363b18d8e]))) (.tip
    ([0xf5bae6ce5a485cdd5463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6d21a465ce55373ad8d8e])) (.tip ([0xf5bae6ce5a485cdd5463ad8d8e]))) (.fork (.tip
    ([0xf5bae6cdda365d215463ae4d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6ce5a375cd95463b20d8e])) (.tip ([0xf5bae6ce5a365d215373b18d8e]))) (.tip
    ([0xf5bae6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda395cd95463b20d8e]))
    (.tip ([0xf5bae6ce5a375cd95463b20d8e]))) (.tip ([0xf5bae6ce5a365d215463adcd8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a485cdd5463ad8d8e])) (.tip ([0xf5bae6cdda395cd95483b18d8e]))) (.tip
    ([0xf5bae6d19a375ce55483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6d21a465ce55373ad8d8e])) (.tip ([0xf5bae6cd9a375d215463ae4d8e]))) (.fork (.tip
    ([0xf5bae6cdda395d195483ad8d8e])) (.tip ([0xf5bae6d21a375ce55363b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6d21a365ce55463adcd8e])) (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375d195483ad8d8e]))
    (.tip ([0xf5bae6cdda395cd95463b20d8e]))) (.tip ([0xf5bae6cd9a375ce55483b18d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a365d215463adcd8e])) (.tip ([0xf5bae6d21a375ce55363b18d8e]))) (.tip
    ([0xf5bae6cdda365d215463ae4d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])) (.tip ([0xf5bae6d19a375ce55483ad8d8e]))) (.fork (.tip
    ([0xf5bae6cdda365d215463ae4d8e])) (.tip ([0xf5bae6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda485ce55463ad8d8e])) (.tip ([0xf5bae6cdda465d215393ad8d8e]))) (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda395cd95483b18d8e]))
    (.tip ([0xf5bae6cd9a375ce55463b20d8e]))) (.fork (.tip ([0xf5bae6ce5a375d215463ad8d8e])) (.tip
    ([0xf5bae6cdda485ce55363b18d8e])))) (.fork (.fork (.tip ([0xf5bae6cdda465ce55483ad8d8e])) (.tip
    ([0xf5bae6cdda365d195483ae4d8e]))) (.tip ([0xf5bae6ce5a485cdd5363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xf5bae6cdda465ce55483ad8d8e])) (.tip ([0xf5bae6ce5a365d215373b18d8e])))
    (.fork (.tip ([0xf5bae6cdda485ce55463ad8d8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e])))) (.fork
    (.fork (.tip ([0xf5bae6d21a365ce55373b18d8e])) (.tip ([0xf5bae6cd9a375ce55483b18d8e]))) (.tip
    ([0xf5bae6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a465d215373ad8d8e]))
    (.tip ([0xf5bae6cdda485ce55463ad8d8e]))) (.tip ([0xf5bae6cdda465d215393ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a375d195483ad8d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.tip
    ([0xf5bae6d21a365ce55373b18d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a465d215373ad8d8e])) (.tip ([0xf5bae6cd9a375ce55483b18d8e]))) (.fork (.tip
    ([0xf5bae6cdda365d195483ae4d8e])) (.tip ([0xf5bae6cdda395cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6d19a365d215393adcd8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.tip
    ([0xf5bae6cdda465ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6d21a365ce55463adcd8e]))
    (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip ([0xf5bae6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cd9a375ce55483b18d8e])) (.tip ([0xf5bae6ce5a375d215363b18d8e]))) (.tip
    ([0xf5bae6d19a365ce55483adcd8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6ce5a375d215463ad8d8e]))) (.fork (.tip
    ([0xf5bae6ce5a375d215363b18d8e])) (.tip ([0xf5bae6ce5a375d215363b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])) (.tip ([0xf5bae6cdda365d215393b18d8e]))) (.tip
    ([0xf5bae6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375d215363b18d8e]))
    (.tip ([0xf5bae6cd9a375ce55463b20d8e]))) (.tip ([0xf5bae6cd9a375d195483ae4d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda365ce55463b20d8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e]))) (.tip
    ([0xf5bae6cdda465ce55483ad8d8e]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xf5bae6d19a375d215393ad8d8e])) (.tip ([0xf5bae6cdda485ce55463ad8d8e]))) (.fork (.tip
    ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6ce5a375cd95463b20d8e])) (.tip ([0xf5bae6cdda395cd95463b20d8e]))) (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a465d215373ad8d8e]))
    (.tip ([0xf5bae6cdda485ce55463ad8d8e]))) (.fork (.tip ([0xf5bae6ce5a365d215463adcd8e])) (.tip
    ([0xf5bae6cdda395d215363b18d8e])))) (.fork (.fork (.tip ([0xf5bae6d21a375ce55463ad8d8e])) (.tip
    ([0xf5bae6cd9a375d215393b18d8e]))) (.tip ([0xf5bae6cdda395d215463ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xf5bae6cdda465d215393ad8d8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e])))
    (.fork (.tip ([0xf5bae6d19a365ce55483adcd8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xf5bae6cdda365d215393b18d8e])) (.tip ([0xf5bae6cd9a375ce55483b18d8e]))) (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375d215363b18d8e]))
    (.tip ([0xf5bae6cdda395d215463ad8d8e]))) (.tip ([0xf5bae6ce5a375d215363b18d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda465ce55483ad8d8e])) (.tip ([0xf5bae6d21a375ce55363b18d8e]))) (.tip
    ([0xf5bae6ce5a485cdd5463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6d21a365ce55373b18d8e])) (.tip ([0xf5bae6cdda485ce55463ad8d8e]))) (.fork (.tip
    ([0xf5bae6cdda365d215463ae4d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6ce5a485cdd5463ad8d8e])) (.tip ([0xf5bae6ce5a365d215373b18d8e]))) (.tip
    ([0xf5bae6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda485ce55463ad8d8e]))
    (.tip ([0xf5bae6ce5a375cd95463b20d8e]))) (.tip ([0xf5bae6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a485cdd5463ad8d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.tip
    ([0xf5bae6d19a375ce55483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6d21a375ce55363b18d8e])) (.tip ([0xf5bae6d21a365ce55373b18d8e]))) (.fork (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])) (.tip ([0xf5bae6cdda485ce55363b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6ce5a365d215373b18d8e])) (.tip ([0xf5bae6cdda365d215463ae4d8e]))) (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a465cdd5483ad8d8e]))
    (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip ([0xf5bae6cd9a375d195483ae4d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a365cdd5483b18d8e])) (.tip ([0xf5bae6ce5a375d215363b18d8e]))) (.tip
    ([0xf5bae6cdda485ce55363b18d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6d21a375ce55463ad8d8e])) (.tip ([0xf5bae6d19a375ce55483ad8d8e]))) (.fork (.tip
    ([0xf5bae6ce5a365d215373b18d8e])) (.tip ([0xf5bae6cdda465ce55483ad8d8e])))) (.fork (.fork (.tip
    ([0xf5bae6d21a375ce55463ad8d8e])) (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip
    ([0xf5bae6ce5a365cdd5483b18d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6d21a375ce55363b18d8e]))
    (.tip ([0xf5bae6cdda365d215463ae4d8e]))) (.fork (.tip ([0xf5bae6cdda395d215463ad8d8e])) (.tip
    ([0xf5bae6cdda485ce55363b18d8e])))) (.fork (.fork (.tip ([0xf5bae6ce5a365cdd5483b18d8e])) (.tip
    ([0xf5bae6cd9a375d195483ae4d8e]))) (.tip ([0xf5bae6cdda395d215363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xf5bae6ce5a465cdd5483ad8d8e])) (.tip ([0xf5bae6ce5a365d215373b18d8e])))
    (.fork (.tip ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e])))) (.fork
    (.fork (.tip ([0xf5bae6d21a375ce55463ad8d8e])) (.tip ([0xf5bae6ce5a365cdd5463b20d8e]))) (.tip
    ([0xf5bae6ce5a365d195483adcd8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375d215463ad8d8e]))
    (.tip ([0xf5bae6cdda485ce55463ad8d8e]))) (.tip ([0xf5bae6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a375d195483ad8d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.tip
    ([0xf5bae6ce5a365d215373b18d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6d19a375ce55483ad8d8e])) (.tip ([0xf5bae6ce5a365d215373b18d8e]))) (.fork (.tip
    ([0xf5bae6cd9a375ce55483b18d8e])) (.tip ([0xf5bae6cdda395cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6ce5a365cdd5463b20d8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e]))) (.tip
    ([0xf5bae6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6d21a365ce55463adcd8e]))
    (.tip ([0xf5bae6cd9a375ce55463b20d8e]))) (.tip ([0xf5bae6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6d19a375ce55483ad8d8e])) (.tip ([0xf5bae6cdda395d215363b18d8e]))) (.tip
    ([0xf5bae6d19a365ce55483adcd8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6cdda485ce55463ad8d8e])) (.tip ([0xf5bae6cd9a375ce55463b20d8e]))) (.fork (.tip
    ([0xf5bae6d21a375ce55363b18d8e])) (.tip ([0xf5bae6cdda485ce55363b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda465ce55483ad8d8e])) (.tip ([0xf5bae6cdda395d215363b18d8e]))) (.tip
    ([0xf5bae6cdda465ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375d215463ad8d8e]))
    (.tip ([0xf5bae6cd9a375ce55463b20d8e]))) (.tip ([0xf5bae6cd9a375d195483ae4d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cd9a375d215463ae4d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.tip
    ([0xf5bae6ce5a365d215373b18d8e])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6d21a365ce55463adcd8e])) (.tip ([0xf5bae6cd9a375d215393b18d8e]))) (.fork (.tip
    ([0xf5bae6ce5a375d215363b18d8e])) (.tip ([0xf5bae6cdda365d195483ae4d8e])))) (.fork (.fork (.tip
    ([0xf5bae6d21a375ce55463ad8d8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e]))) (.tip
    ([0xf5bae6d19a375ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a365d215373b18d8e]))
    (.tip ([0xf5bae6cdda395d215463ad8d8e]))) (.fork (.tip ([0xf5bae6cdda395d195483ad8d8e])) (.tip
    ([0xf5bae6cdda485ce55363b18d8e])))) (.fork (.fork (.tip ([0xf5bae6cdda485ce55463ad8d8e])) (.tip
    ([0xf5bae6cd9a375ce55483b18d8e]))) (.tip ([0xf5bae6cdda365d215393b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xf5bae6ce5a465d215373ad8d8e])) (.tip ([0xf5bae6ce5a375d215363b18d8e])))
    (.fork (.tip ([0xf5bae6cdda365d215463ae4d8e])) (.tip ([0xf5bae6cd9a375ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xf5bae6ce5a365d195483adcd8e])) (.tip ([0xf5bae6d21a375ce55463ad8d8e]))) (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda365ce55483b18d8e]))
    (.tip ([0xf5bae6cdda485ce55463ad8d8e]))) (.tip ([0xf5bae6ce5a485cdd5363b18d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda465ce55483ad8d8e])) (.tip ([0xf5bae6ce5a485cdd5363b18d8e]))) (.tip
    ([0xf5bae6cdda395d215463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6cdda465ce55483ad8d8e])) (.tip ([0xf5bae6cd9a375d215393b18d8e]))) (.fork (.tip
    ([0xf5bae6cdda365d195483ae4d8e])) (.tip ([0xf5bae6cd9a375ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6ce5a485cdd5463ad8d8e])) (.tip ([0xf5bae6d21a365ce55373b18d8e]))) (.tip
    ([0xf5bae6cdda365d195483ae4d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375d215363b18d8e]))
    (.tip ([0xf5bae6ce5a365cdd5463b20d8e]))) (.tip ([0xf5bae6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a365cdd5463b20d8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e]))) (.tip
    ([0xf5bae6cdda485ce55363b18d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6cdda365ce55483b18d8e])) (.tip ([0xf5bae6cd9a375d215463ae4d8e]))) (.fork (.tip
    ([0xf5bae6cdda395d195483ad8d8e])) (.tip ([0xf5bae6d21a375ce55363b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6d19a375d215393ad8d8e])) (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip
    ([0xf5bae6ce5a365d195483adcd8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375d215463ad8d8e]))
    (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip ([0xf5bae6ce5a375d195483ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a365cdd5463b20d8e])) (.tip ([0xf5bae6d21a375ce55363b18d8e]))) (.tip
    ([0xf5bae6cdda465ce55483ad8d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a375d215363b18d8e])) (.tip ([0xf5bae6cdda465ce55483ad8d8e]))) (.fork (.tip
    ([0xf5bae6cd9a375d215463ae4d8e])) (.tip ([0xf5bae6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.tip
    ([0xf5bae6d21a365ce55463adcd8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e]))) (.tip
    ([0xf5bae6d19a375ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda395d215463ad8d8e]))
    (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip ([0xf5bae6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda465ce55483ad8d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.tip
    ([0xf5bae6cdda465ce55483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a485cdd5463ad8d8e])) (.tip ([0xf5bae6d21a375ce55363b18d8e]))) (.fork (.tip
    ([0xf5bae6cdda485ce55463ad8d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6d21a465ce55373ad8d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.tip
    ([0xf5bae6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6d21a465ce55373ad8d8e]))
    (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip ([0xf5bae6cdda465d215393ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a375cd95483b18d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.tip
    ([0xf5bae6ce5a485cdd5363b18d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6cdda465d215393ad8d8e])) (.tip ([0xf5bae6cd9a375ce55483b18d8e]))) (.fork (.tip
    ([0xf5bae6ce5a375cd95483b18d8e])) (.tip ([0xf5bae6cdda395cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cd9a375d215393b18d8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e]))) (.tip
    ([0xf5bae6cdda465ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a365cdd5463b20d8e]))
    (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip ([0xf5bae6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a465cdd5483ad8d8e])) (.tip ([0xf5bae6cdda395d215363b18d8e]))) (.tip
    ([0xf5bae6cdda395d215463ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6ce5a365d215463adcd8e]))) (.fork (.tip
    ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6ce5a485cdd5363b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e]))) (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375cd95463b20d8e]))
    (.tip ([0xf5bae6ce5a375cd95463b20d8e]))) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6cdda395cd95483b18d8e]))) (.tip
    ([0xf5bae6d19a375ce55483ad8d8e])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xf5bae6d19a365ce55483adcd8e])) (.tip ([0xf5bae6cdda465ce55483ad8d8e])))
    (.fork (.tip ([0xf5bae6cdda395d215463ad8d8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e])))) (.fork
    (.fork (.tip ([0xf5bae6cdda395cd95463b20d8e])) (.tip ([0xf5bae6cdda395cd95463b20d8e]))) (.tip
    ([0xf5bae6cdda365ce55483b18d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda395d215363b18d8e]))
    (.tip ([0xf5bae6d21a375ce55463ad8d8e]))) (.fork (.tip ([0xf5bae6cdda395d215463ad8d8e])) (.tip
    ([0xf5bae6ce5a375d215363b18d8e])))) (.fork (.fork (.tip ([0xf5bae6cdda365ce55463b20d8e])) (.tip
    ([0xf5bae6cdda365ce55483b18d8e]))) (.tip ([0xf5bae6ce5a365d195483adcd8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xf5bae6d19a375d215393ad8d8e])) (.tip ([0xf5bae6cd9a375ce55483b18d8e])))
    (.fork (.tip ([0xf5bae6cdda395cd95483b18d8e])) (.tip ([0xf5bae6cd9a375ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xf5bae6cdda365d215393b18d8e])) (.tip ([0xf5bae6cd9a375ce55483b18d8e]))) (.tip
    ([0xf5bae6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda395cd95463b20d8e]))
    (.tip ([0xf5bae6cdda395d215463ad8d8e]))) (.tip ([0xf5bae6cdda365d215463ae4d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a465cdd5483ad8d8e])) (.tip ([0xf5bae6d21a375ce55363b18d8e]))) (.tip
    ([0xf5bae6ce5a485cdd5463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a365d215373b18d8e])) (.tip ([0xf5bae6d21a375ce55463ad8d8e]))) (.fork (.tip
    ([0xf5bae6cdda365d215463ae4d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6ce5a485cdd5463ad8d8e])) (.tip ([0xf5bae6ce5a485cdd5363b18d8e]))) (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda485ce55463ad8d8e]))
    (.tip ([0xf5bae6ce5a375cd95463b20d8e]))) (.tip ([0xf5bae6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a365cdd5483b18d8e])) (.tip ([0xf5bae6cdda395cd95483b18d8e]))) (.tip
    ([0xf5bae6ce5a465cdd5483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6cdda485ce55463ad8d8e])) (.tip ([0xf5bae6d21a365ce55373b18d8e]))) (.fork (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])) (.tip ([0xf5bae6cdda395cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda395d215463ad8d8e])) (.tip ([0xf5bae6cdda365d215463ae4d8e]))) (.tip
    ([0xf5bae6cdda365ce55483b18d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375d195483ad8d8e]))
    (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip ([0xf5bae6cd9a375d195483ae4d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda365ce55483b18d8e])) (.tip ([0xf5bae6cdda395d215363b18d8e]))) (.tip
    ([0xf5bae6ce5a485cdd5363b18d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6d19a375ce55483ad8d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.fork (.tip
    ([0xf5bae6ce5a365d215373b18d8e])) (.tip ([0xf5bae6cdda465ce55483ad8d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda485ce55463ad8d8e])) (.tip ([0xf5bae6cdda365d215463ae4d8e]))) (.tip
    ([0xf5bae6ce5a375cd95483b18d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6d21a375ce55363b18d8e]))
    (.tip ([0xf5bae6cdda365d215463ae4d8e]))) (.fork (.tip ([0xf5bae6cdda395d215463ad8d8e])) (.tip
    ([0xf5bae6d21a375ce55363b18d8e])))) (.fork (.fork (.tip ([0xf5bae6ce5a485cdd5463ad8d8e])) (.tip
    ([0xf5bae6cdda365ce55483b18d8e]))) (.tip ([0xf5bae6cdda395d215363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xf5bae6cdda465d215393ad8d8e])) (.tip ([0xf5bae6cdda395d215363b18d8e])))
    (.fork (.tip ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6cdda485ce55463ad8d8e]))) (.tip
    ([0xf5bae6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda395d215463ad8d8e]))
    (.tip ([0xf5bae6d21a375ce55463ad8d8e]))) (.tip ([0xf5bae6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a365cdd5483b18d8e])) (.tip ([0xf5bae6cdda395cd95483b18d8e]))) (.tip
    ([0xf5bae6cdda395d195483ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6d19a375ce55483ad8d8e])) (.tip ([0xf5bae6cdda365d215393b18d8e]))) (.fork (.tip
    ([0xf5bae6cd9a375ce55483b18d8e])) (.tip ([0xf5bae6cdda395cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda485ce55463ad8d8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e]))) (.tip
    ([0xf5bae6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6d21a375ce55463ad8d8e]))
    (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip ([0xf5bae6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda465ce55483ad8d8e])) (.tip ([0xf5bae6ce5a375d215363b18d8e]))) (.tip
    ([0xf5bae6d19a375ce55483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a485cdd5463ad8d8e])) (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.fork (.tip
    ([0xf5bae6cdda485ce55363b18d8e])) (.tip ([0xf5bae6ce5a485cdd5363b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda465d215393ad8d8e])) (.tip ([0xf5bae6ce5a375d215363b18d8e]))) (.tip
    ([0xf5bae6cdda465d215393ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda395d215463ad8d8e]))
    (.tip ([0xf5bae6cd9a375ce55463b20d8e]))) (.tip ([0xf5bae6cdda365d195483ae4d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a365cdd5483b18d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.tip
    ([0xf5bae6d19a375ce55483ad8d8e])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a365d215463adcd8e])) (.tip ([0xf5bae6cdda365d215393b18d8e]))) (.fork (.tip
    ([0xf5bae6cdda395d215363b18d8e])) (.tip ([0xf5bae6cdda365d195483ae4d8e])))) (.fork (.fork (.tip
    ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.tip
    ([0xf5bae6d19a375ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda465d215393ad8d8e]))
    (.tip ([0xf5bae6ce5a375d215463ad8d8e]))) (.fork (.tip ([0xf5bae6ce5a375d195483ad8d8e])) (.tip
    ([0xf5bae6ce5a485cdd5363b18d8e])))) (.fork (.fork (.tip ([0xf5bae6cdda485ce55463ad8d8e])) (.tip
    ([0xf5bae6cdda365ce55483b18d8e]))) (.tip ([0xf5bae6ce5a485cdd5463ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xf5bae6d19a365d215393adcd8e])) (.tip ([0xf5bae6cdda485ce55363b18d8e])))
    (.fork (.tip ([0xf5bae6cdda395d215463ad8d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xf5bae6d21a365ce55463adcd8e])) (.tip ([0xf5bae6d21a375ce55463ad8d8e]))) (.tip
    ([0xf5bae6cdda365d195483ae4d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda365ce55483b18d8e]))
    (.tip ([0xf5bae6d21a375ce55463ad8d8e]))) (.tip ([0xf5bae6ce5a485cdd5463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a465cdd5483ad8d8e])) (.tip ([0xf5bae6d21a375ce55363b18d8e]))) (.tip
    ([0xf5bae6ce5a375d215463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6cdda485ce55463ad8d8e]))) (.fork (.tip
    ([0xf5bae6cdda365d215463ae4d8e])) (.tip ([0xf5bae6cdda395cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda395cd95463b20d8e])) (.tip ([0xf5bae6cdda365d215393b18d8e]))) (.tip
    ([0xf5bae6ce5a365d195483adcd8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda395cd95463b20d8e]))
    (.tip ([0xf5bae6cdda395cd95463b20d8e]))) (.tip ([0xf5bae6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda485ce55463ad8d8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e]))) (.tip
    ([0xf5bae6cdda465ce55483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6d21a365ce55373b18d8e])) (.tip ([0xf5bae6cdda365d215463ae4d8e]))) (.fork (.tip
    ([0xf5bae6cdda395d195483ad8d8e])) (.tip ([0xf5bae6cdda485ce55363b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda365d215393b18d8e])) (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip
    ([0xf5bae6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375d195483ad8d8e]))
    (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip ([0xf5bae6cd9a375ce55483b18d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda365ce55463b20d8e])) (.tip ([0xf5bae6d21a375ce55363b18d8e]))) (.tip
    ([0xf5bae6cdda465ce55483ad8d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6cdda395d195483ad8d8e])) (.tip ([0xf5bae6d19a375ce55483ad8d8e]))) (.fork (.tip
    ([0xf5bae6cd9a375d215463ae4d8e])) (.tip ([0xf5bae6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.tip
    ([0xf5bae6d21a375ce55463ad8d8e])) (.tip ([0xf5bae6cdda395d215463ad8d8e]))) (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375d215463ad8d8e]))
    (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.fork (.tip ([0xf5bae6ce5a375d215463ad8d8e])) (.tip
    ([0xf5bae6cdda485ce55363b18d8e])))) (.fork (.fork (.tip ([0xf5bae6cdda465ce55483ad8d8e])) (.tip
    ([0xf5bae6cd9a375ce55483b18d8e]))) (.tip ([0xf5bae6d21a465ce55373ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xf5bae6ce5a465cdd5483ad8d8e])) (.tip ([0xf5bae6cdda365d215393b18d8e])))
    (.fork (.tip ([0xf5bae6cdda485ce55463ad8d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xf5bae6ce5a465d215373ad8d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.tip
    ([0xf5bae6cdda465ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a465d215373ad8d8e]))
    (.tip ([0xf5bae6cd9a375ce55463b20d8e]))) (.tip ([0xf5bae6ce5a465d215373ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda395d195483ad8d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.tip
    ([0xf5bae6d21a365ce55373b18d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6cdda465d215393ad8d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.fork (.tip
    ([0xf5bae6ce5a375cd95483b18d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6d19a365ce55483adcd8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e]))) (.tip
    ([0xf5bae6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375cd95463b20d8e]))
    (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip ([0xf5bae6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a465cdd5483ad8d8e])) (.tip ([0xf5bae6ce5a375d215363b18d8e]))) (.tip
    ([0xf5bae6ce5a375d215463ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6cdda395d215463ad8d8e])) (.tip ([0xf5bae6ce5a375d215463ad8d8e]))) (.fork (.tip
    ([0xf5bae6cdda395d215363b18d8e])) (.tip ([0xf5bae6ce5a485cdd5363b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda395d195483ad8d8e])) (.tip ([0xf5bae6ce5a365d215373b18d8e]))) (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375cd95463b20d8e]))
    (.tip ([0xf5bae6ce5a365cdd5463b20d8e]))) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a365d215463adcd8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.tip
    ([0xf5bae6d19a375ce55483ad8d8e]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xf5bae6d19a365d215393adcd8e])) (.tip ([0xf5bae6cdda485ce55463ad8d8e]))) (.fork (.tip
    ([0xf5bae6ce5a365d215463adcd8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda395cd95463b20d8e])) (.tip ([0xf5bae6cdda395cd95463b20d8e]))) (.tip
    ([0xf5bae6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda465d215393ad8d8e]))
    (.tip ([0xf5bae6d21a365ce55463adcd8e]))) (.fork (.tip ([0xf5bae6ce5a375d195483ad8d8e])) (.tip
    ([0xf5bae6ce5a485cdd5363b18d8e])))) (.fork (.fork (.tip ([0xf5bae6d21a375ce55463ad8d8e])) (.tip
    ([0xf5bae6cdda395d215363b18d8e]))) (.tip ([0xf5bae6cdda485ce55463ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xf5bae6d19a375d215393ad8d8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e])))
    (.fork (.tip ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6cd9a375ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xf5bae6cdda365d215393b18d8e])) (.tip ([0xf5bae6cdda395d215463ad8d8e]))) (.tip
    ([0xf5bae6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda365ce55483b18d8e]))
    (.tip ([0xf5bae6d21a375ce55463ad8d8e]))) (.tip ([0xf5bae6cdda395d215363b18d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a365cdd5483b18d8e])) (.tip ([0xf5bae6d21a375ce55363b18d8e]))) (.tip
    ([0xf5bae6ce5a485cdd5463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a465d215373ad8d8e])) (.tip ([0xf5bae6d21a375ce55463ad8d8e]))) (.fork (.tip
    ([0xf5bae6cdda365d215463ae4d8e])) (.tip ([0xf5bae6cdda395cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6ce5a365cdd5463b20d8e])) (.tip ([0xf5bae6cdda365d215393b18d8e]))) (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375cd95463b20d8e]))
    (.tip ([0xf5bae6cdda395cd95463b20d8e]))) (.tip ([0xf5bae6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda485ce55463ad8d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.tip
    ([0xf5bae6cdda465ce55483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6d21a465ce55373ad8d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.fork (.tip
    ([0xf5bae6ce5a365d195483adcd8e])) (.tip ([0xf5bae6cdda485ce55363b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda365d215393b18d8e])) (.tip ([0xf5bae6cd9a375ce55463b20d8e]))) (.tip
    ([0xf5bae6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a465cdd5483ad8d8e]))
    (.tip ([0xf5bae6cdda395cd95463b20d8e]))) (.tip ([0xf5bae6cd9a375d195483ae4d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda365d215463ae4d8e])) (.tip ([0xf5bae6cdda395d215363b18d8e]))) (.tip
    ([0xf5bae6cdda365ce55483b18d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6cdda465ce55483ad8d8e]))) (.fork (.tip
    ([0xf5bae6ce5a365d215373b18d8e])) (.tip ([0xf5bae6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.tip
    ([0xf5bae6d21a375ce55463ad8d8e])) (.tip ([0xf5bae6ce5a365cdd5463b20d8e]))) (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a375cd95483b18d8e]))
    (.tip ([0xf5bae6cd9a375ce55463b20d8e]))) (.fork (.tip ([0xf5bae6cdda395d215463ad8d8e])) (.tip
    ([0xf5bae6cd9a375ce55483b18d8e])))) (.fork (.fork (.tip ([0xf5bae6cdda465ce55483ad8d8e])) (.tip
    ([0xf5bae6cdda365d195483ae4d8e]))) (.tip ([0xf5bae6cdda485ce55363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xf5bae6ce5a465cdd5483ad8d8e])) (.tip ([0xf5bae6cdda365d215393b18d8e])))
    (.fork (.tip ([0xf5bae6ce5a365d215463adcd8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xf5bae6ce5a365d215373b18d8e])) (.tip ([0xf5bae6cd9a375d215393b18d8e]))) (.tip
    ([0xf5bae6cdda365d195483ae4d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda395d215463ad8d8e]))
    (.tip ([0xf5bae6d21a375ce55463ad8d8e]))) (.tip ([0xf5bae6ce5a465d215373ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda395d195483ad8d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.tip
    ([0xf5bae6ce5a365d215373b18d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a465d215373ad8d8e])) (.tip ([0xf5bae6cdda365d215393b18d8e]))) (.fork (.tip
    ([0xf5bae6ce5a365d195483adcd8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda365ce55463b20d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.tip
    ([0xf5bae6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6d21a365ce55463adcd8e]))
    (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip ([0xf5bae6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda465ce55483ad8d8e])) (.tip ([0xf5bae6ce5a375d215363b18d8e]))) (.tip
    ([0xf5bae6d19a365ce55483adcd8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a485cdd5363b18d8e])) (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.fork (.tip
    ([0xf5bae6cdda365ce55483b18d8e])) (.tip ([0xf5bae6ce5a375d215363b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda465ce55483ad8d8e])) (.tip ([0xf5bae6cdda365d195483ae4d8e]))) (.tip
    ([0xf5bae6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda395d215463ad8d8e]))
    (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip ([0xf5bae6cd9a375d195483ae4d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cd9a375ce55463b20d8e])) (.tip ([0xf5bae6ce5a365cdd5483b18d8e]))) (.tip
    ([0xf5bae6cdda465ce55483ad8d8e])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a365d195483adcd8e])) (.tip ([0xf5bae6cdda365d215393b18d8e]))) (.fork (.tip
    ([0xf5bae6ce5a375d215363b18d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda485ce55463ad8d8e])) (.tip ([0xf5bae6cdda365d215463ae4d8e]))) (.tip
    ([0xf5bae6d19a365ce55483adcd8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda365d215393b18d8e]))
    (.tip ([0xf5bae6cd9a375d215463ae4d8e]))) (.fork (.tip ([0xf5bae6ce5a375d195483ad8d8e])) (.tip
    ([0xf5bae6d21a375ce55363b18d8e])))) (.fork (.fork (.tip ([0xf5bae6cdda485ce55463ad8d8e])) (.tip
    ([0xf5bae6cd9a375ce55483b18d8e]))) (.tip ([0xf5bae6cdda365ce55483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xf5bae6ce5a465d215373ad8d8e])) (.tip ([0xf5bae6cdda395d215363b18d8e])))
    (.fork (.tip ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xf5bae6d19a375d215393ad8d8e])) (.tip ([0xf5bae6cdda485ce55463ad8d8e]))) (.tip
    ([0xf5bae6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda365ce55483b18d8e]))
    (.tip ([0xf5bae6ce5a485cdd5463ad8d8e]))) (.tip ([0xf5bae6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a465cdd5483ad8d8e])) (.tip ([0xf5bae6ce5a485cdd5363b18d8e]))) (.tip
    ([0xf5bae6cdda485ce55463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6d19a375ce55483ad8d8e])) (.tip ([0xf5bae6cd9a375d215393b18d8e]))) (.fork (.tip
    ([0xf5bae6cd9a375d195483ae4d8e])) (.tip ([0xf5bae6cd9a375ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda485ce55463ad8d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.tip
    ([0xf5bae6d19a375ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a365d215463adcd8e]))
    (.tip ([0xf5bae6ce5a365cdd5463b20d8e]))) (.tip ([0xf5bae6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a375cd95463b20d8e])) (.tip ([0xf5bae6cdda395cd95483b18d8e]))) (.tip
    ([0xf5bae6ce5a485cdd5363b18d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a485cdd5463ad8d8e])) (.tip ([0xf5bae6cdda365d215463ae4d8e]))) (.fork (.tip
    ([0xf5bae6cdda395d195483ad8d8e])) (.tip ([0xf5bae6cdda485ce55363b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda465d215393ad8d8e])) (.tip ([0xf5bae6ce5a375d215363b18d8e]))) (.tip
    ([0xf5bae6ce5a365d195483adcd8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6d21a375ce55463ad8d8e]))
    (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip ([0xf5bae6ce5a375d195483ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cd9a375d215393b18d8e])) (.tip ([0xf5bae6cdda485ce55363b18d8e]))) (.tip
    ([0xf5bae6d19a375ce55483ad8d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])) (.tip ([0xf5bae6cdda485ce55463ad8d8e]))) (.fork (.tip
    ([0xf5bae6cd9a375d215463ae4d8e])) (.tip ([0xf5bae6cdda395d195483ad8d8e])))) (.fork (.fork (.tip
    ([0xf5bae6ce5a375cd95463b20d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.tip
    ([0xf5bae6d19a375ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6d21a375ce55463ad8d8e]))
    (.tip ([0xf5bae6ce5a375cd95463b20d8e]))) (.tip ([0xf5bae6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda365ce55483b18d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.tip
    ([0xf5bae6cdda485ce55463ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6ce5a485cdd5463ad8d8e])) (.tip ([0xf5bae6d21a375ce55363b18d8e]))) (.fork (.tip
    ([0xf5bae6d21a375ce55463ad8d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6d21a465ce55373ad8d8e])) (.tip ([0xf5bae6cdda395cd95483b18d8e]))) (.tip
    ([0xf5bae6cdda465ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6d21a465ce55373ad8d8e]))
    (.tip ([0xf5bae6cdda485ce55463ad8d8e]))) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda395cd95483b18d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.tip
    ([0xf5bae6cdda485ce55363b18d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6d19a375d215393ad8d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.fork (.tip
    ([0xf5bae6cdda395cd95483b18d8e])) (.tip ([0xf5bae6cd9a375ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cd9a375d215393b18d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.tip
    ([0xf5bae6ce5a365cdd5483b18d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6ce5a365cdd5463b20d8e]))
    (.tip ([0xf5bae6cdda365ce55463b20d8e]))) (.tip ([0xf5bae6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xf5bae6ce5a465cdd5483ad8d8e])) (.tip ([0xf5bae6ce5a375d215363b18d8e]))) (.tip
    ([0xf5bae6ce5a375d215463ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xf5bae6cdda395d215463ad8d8e])) (.tip ([0xf5bae6d21a375ce55463ad8d8e]))) (.fork (.tip
    ([0xf5bae6ce5a375d215463ad8d8e])) (.tip ([0xf5bae6ce5a375d215363b18d8e])))) (.fork (.fork (.tip
    ([0xf5bae6cdda395d195483ad8d8e])) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.tip
    ([0xf5bae6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xf5bae6cdda395cd95463b20d8e]))
    (.tip ([0xf5bae6cdda395cd95463b20d8e]))) (.tip ([0xf5bae6cdda365ce55483b18d8e]))) (.fork (.fork
    (.tip ([0xf5bae6cdda395d215463ad8d8e])) (.tip ([0xf5bae6ce5a375cd95483b18d8e]))) (.tip
    ([0xf5bae6cdda465ce55483ad8d8e]))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0xb9bbd6d19a365d215393adcd8e])) (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e]))) (.fork (.tip ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip
    ([0xb9bbd6cdda395cd95483b18d8e])))) (.fork (.fork (.tip ([0xb9bbd6ce5a375cd95463b20d8e])) (.tip
    ([0xb9bbd6ce5a375cd95463b20d8e]))) (.tip ([0xb9bbd6cdda365ce55483b18d8e])))) (.fork (.fork
    (.fork (.tip ([0xb9bbd6ce5a375d215363b18d8e])) (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))) (.fork
    (.tip ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6cdda395d215363b18d8e])))) (.fork (.fork
    (.tip ([0xb9bbd6cdda365ce55463b20d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d19a375d215393ad8d8e])) (.tip ([0xb9bbd6cd9a375ce55483b18d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a375cd95483b18d8e])) (.tip ([0xb9bbd6cd9a375ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda365d215393b18d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda395cd95463b20d8e]))
    (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))) (.tip ([0xb9bbd6ce5a365d215463adcd8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda465ce55483ad8d8e])) (.tip ([0xb9bbd6cdda485ce55363b18d8e]))) (.tip
    ([0xb9bbd6ce5a365d215463adcd8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])) (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))) (.fork (.tip
    ([0xb9bbd6cdda365d215463ae4d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda395cd95463b20d8e])) (.tip ([0xb9bbd6ce5a485cdd5363b18d8e]))) (.tip
    ([0xb9bbd6d19a365ce55483adcd8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6d21a375ce55463ad8d8e]))
    (.tip ([0xb9bbd6cdda395cd95463b20d8e]))) (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a365d215373b18d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.tip
    ([0xb9bbd6ce5a465cdd5483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a485cdd5463ad8d8e])) (.tip ([0xb9bbd6cdda485ce55363b18d8e]))) (.fork (.tip
    ([0xb9bbd6d21a375ce55463ad8d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6cd9a375d215463ae4d8e]))) (.tip
    ([0xb9bbd6ce5a365cdd5483b18d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375d195483ad8d8e]))
    (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip ([0xb9bbd6cd9a375d195483ae4d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda365d215393b18d8e])) (.tip ([0xb9bbd6ce5a375d215363b18d8e]))) (.tip
    ([0xb9bbd6ce5a485cdd5363b18d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d19a375d215393ad8d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a375d215363b18d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6d21a375ce55463ad8d8e])) (.tip ([0xb9bbd6ce5a365d215463adcd8e]))) (.tip
    ([0xb9bbd6ce5a375cd95483b18d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375d215363b18d8e]))
    (.tip ([0xb9bbd6cd9a375d215463ae4d8e]))) (.fork (.tip ([0xb9bbd6cdda395d215463ad8d8e])) (.tip
    ([0xb9bbd6cdda485ce55363b18d8e])))) (.fork (.fork (.tip ([0xb9bbd6ce5a485cdd5463ad8d8e])) (.tip
    ([0xb9bbd6cd9a375ce55483b18d8e]))) (.tip ([0xb9bbd6ce5a365d215373b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xb9bbd6ce5a465d215373ad8d8e])) (.tip ([0xb9bbd6ce5a375d215363b18d8e])))
    (.fork (.tip ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6cd9a375ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xb9bbd6d19a375ce55483ad8d8e])) (.tip ([0xb9bbd6ce5a485cdd5463ad8d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))
    (.tip ([0xb9bbd6ce5a485cdd5463ad8d8e]))) (.tip ([0xb9bbd6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda465ce55483ad8d8e])) (.tip ([0xb9bbd6cdda485ce55363b18d8e]))) (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e])) (.tip ([0xb9bbd6ce5a365d215373b18d8e]))) (.fork (.tip
    ([0xb9bbd6cd9a375ce55483b18d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6ce5a485cdd5463ad8d8e])) (.tip ([0xb9bbd6d21a365ce55373b18d8e]))) (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a365d215463adcd8e]))
    (.tip ([0xb9bbd6cd9a375ce55463b20d8e]))) (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6d19a375ce55483ad8d8e])) (.tip ([0xb9bbd6ce5a375d215363b18d8e]))) (.tip
    ([0xb9bbd6ce5a365d195483adcd8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip ([0xb9bbd6cd9a375ce55463b20d8e]))) (.fork (.tip
    ([0xb9bbd6d21a375ce55363b18d8e])) (.tip ([0xb9bbd6ce5a485cdd5363b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda465d215393ad8d8e])) (.tip ([0xb9bbd6cdda395d215363b18d8e]))) (.tip
    ([0xb9bbd6d19a365ce55483adcd8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))
    (.tip ([0xb9bbd6cd9a375ce55463b20d8e]))) (.tip ([0xb9bbd6cdda395d195483ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cd9a375ce55483b18d8e])) (.tip ([0xb9bbd6d21a365ce55373b18d8e]))) (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d19a365d215393adcd8e])) (.tip ([0xb9bbd6cd9a375d215393b18d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a365d215463adcd8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6cdda365d215393b18d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a465d215373ad8d8e]))
    (.tip ([0xb9bbd6d21a365ce55463adcd8e]))) (.fork (.tip ([0xb9bbd6cdda395d195483ad8d8e])) (.tip
    ([0xb9bbd6cdda485ce55363b18d8e])))) (.fork (.fork (.tip ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip
    ([0xb9bbd6cdda395d215363b18d8e]))) (.tip ([0xb9bbd6ce5a485cdd5463ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xb9bbd6d19a375d215393ad8d8e])) (.tip ([0xb9bbd6ce5a485cdd5363b18d8e])))
    (.fork (.tip ([0xb9bbd6ce5a365d215463adcd8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xb9bbd6ce5a365d215463adcd8e])) (.tip ([0xb9bbd6cdda395d215463ad8d8e]))) (.tip
    ([0xb9bbd6ce5a365d195483adcd8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda365ce55483b18d8e]))
    (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))) (.tip ([0xb9bbd6ce5a485cdd5463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda365ce55483b18d8e])) (.tip ([0xb9bbd6cdda485ce55363b18d8e]))) (.tip
    ([0xb9bbd6ce5a485cdd5463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d21a465ce55373ad8d8e])) (.tip ([0xb9bbd6ce5a485cdd5463ad8d8e]))) (.fork (.tip
    ([0xb9bbd6cdda365d215463ae4d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6ce5a375cd95463b20d8e])) (.tip ([0xb9bbd6ce5a365d215373b18d8e]))) (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda395cd95463b20d8e]))
    (.tip ([0xb9bbd6ce5a375cd95463b20d8e]))) (.tip ([0xb9bbd6ce5a365d215463adcd8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a485cdd5463ad8d8e])) (.tip ([0xb9bbd6cdda395cd95483b18d8e]))) (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d21a465ce55373ad8d8e])) (.tip ([0xb9bbd6cd9a375d215463ae4d8e]))) (.fork (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])) (.tip ([0xb9bbd6d21a375ce55363b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6d21a365ce55463adcd8e])) (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375d195483ad8d8e]))
    (.tip ([0xb9bbd6cdda395cd95463b20d8e]))) (.tip ([0xb9bbd6cd9a375ce55483b18d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a365d215463adcd8e])) (.tip ([0xb9bbd6d21a375ce55363b18d8e]))) (.tip
    ([0xb9bbd6cdda365d215463ae4d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])) (.tip ([0xb9bbd6d19a375ce55483ad8d8e]))) (.fork (.tip
    ([0xb9bbd6cdda365d215463ae4d8e])) (.tip ([0xb9bbd6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip ([0xb9bbd6cdda465d215393ad8d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda395cd95483b18d8e]))
    (.tip ([0xb9bbd6cd9a375ce55463b20d8e]))) (.fork (.tip ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip
    ([0xb9bbd6cdda485ce55363b18d8e])))) (.fork (.fork (.tip ([0xb9bbd6cdda465ce55483ad8d8e])) (.tip
    ([0xb9bbd6cdda365d195483ae4d8e]))) (.tip ([0xb9bbd6ce5a485cdd5363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xb9bbd6cdda465ce55483ad8d8e])) (.tip ([0xb9bbd6ce5a365d215373b18d8e])))
    (.fork (.tip ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e])))) (.fork
    (.fork (.tip ([0xb9bbd6d21a365ce55373b18d8e])) (.tip ([0xb9bbd6cd9a375ce55483b18d8e]))) (.tip
    ([0xb9bbd6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a465d215373ad8d8e]))
    (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))) (.tip ([0xb9bbd6cdda465d215393ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a375d195483ad8d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.tip
    ([0xb9bbd6d21a365ce55373b18d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a465d215373ad8d8e])) (.tip ([0xb9bbd6cd9a375ce55483b18d8e]))) (.fork (.tip
    ([0xb9bbd6cdda365d195483ae4d8e])) (.tip ([0xb9bbd6cdda395cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6d19a365d215393adcd8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6d21a365ce55463adcd8e]))
    (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cd9a375ce55483b18d8e])) (.tip ([0xb9bbd6ce5a375d215363b18d8e]))) (.tip
    ([0xb9bbd6d19a365ce55483adcd8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a375d215363b18d8e])) (.tip ([0xb9bbd6ce5a375d215363b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])) (.tip ([0xb9bbd6cdda365d215393b18d8e]))) (.tip
    ([0xb9bbd6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375d215363b18d8e]))
    (.tip ([0xb9bbd6cd9a375ce55463b20d8e]))) (.tip ([0xb9bbd6cd9a375d195483ae4d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda365ce55463b20d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e]))) (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xb9bbd6d19a375d215393ad8d8e])) (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6ce5a375cd95463b20d8e])) (.tip ([0xb9bbd6cdda395cd95463b20d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a465d215373ad8d8e]))
    (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))) (.fork (.tip ([0xb9bbd6ce5a365d215463adcd8e])) (.tip
    ([0xb9bbd6cdda395d215363b18d8e])))) (.fork (.fork (.tip ([0xb9bbd6d21a375ce55463ad8d8e])) (.tip
    ([0xb9bbd6cd9a375d215393b18d8e]))) (.tip ([0xb9bbd6cdda395d215463ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xb9bbd6cdda465d215393ad8d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e])))
    (.fork (.tip ([0xb9bbd6d19a365ce55483adcd8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xb9bbd6cdda365d215393b18d8e])) (.tip ([0xb9bbd6cd9a375ce55483b18d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375d215363b18d8e]))
    (.tip ([0xb9bbd6cdda395d215463ad8d8e]))) (.tip ([0xb9bbd6ce5a375d215363b18d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda465ce55483ad8d8e])) (.tip ([0xb9bbd6d21a375ce55363b18d8e]))) (.tip
    ([0xb9bbd6ce5a485cdd5463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d21a365ce55373b18d8e])) (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))) (.fork (.tip
    ([0xb9bbd6cdda365d215463ae4d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6ce5a485cdd5463ad8d8e])) (.tip ([0xb9bbd6ce5a365d215373b18d8e]))) (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))
    (.tip ([0xb9bbd6ce5a375cd95463b20d8e]))) (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a485cdd5463ad8d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d21a375ce55363b18d8e])) (.tip ([0xb9bbd6d21a365ce55373b18d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])) (.tip ([0xb9bbd6cdda485ce55363b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6ce5a365d215373b18d8e])) (.tip ([0xb9bbd6cdda365d215463ae4d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a465cdd5483ad8d8e]))
    (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip ([0xb9bbd6cd9a375d195483ae4d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a365cdd5483b18d8e])) (.tip ([0xb9bbd6ce5a375d215363b18d8e]))) (.tip
    ([0xb9bbd6cdda485ce55363b18d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d21a375ce55463ad8d8e])) (.tip ([0xb9bbd6d19a375ce55483ad8d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a365d215373b18d8e])) (.tip ([0xb9bbd6cdda465ce55483ad8d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6d21a375ce55463ad8d8e])) (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip
    ([0xb9bbd6ce5a365cdd5483b18d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6d21a375ce55363b18d8e]))
    (.tip ([0xb9bbd6cdda365d215463ae4d8e]))) (.fork (.tip ([0xb9bbd6cdda395d215463ad8d8e])) (.tip
    ([0xb9bbd6cdda485ce55363b18d8e])))) (.fork (.fork (.tip ([0xb9bbd6ce5a365cdd5483b18d8e])) (.tip
    ([0xb9bbd6cd9a375d195483ae4d8e]))) (.tip ([0xb9bbd6cdda395d215363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xb9bbd6ce5a465cdd5483ad8d8e])) (.tip ([0xb9bbd6ce5a365d215373b18d8e])))
    (.fork (.tip ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e])))) (.fork
    (.fork (.tip ([0xb9bbd6d21a375ce55463ad8d8e])) (.tip ([0xb9bbd6ce5a365cdd5463b20d8e]))) (.tip
    ([0xb9bbd6ce5a365d195483adcd8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))
    (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))) (.tip ([0xb9bbd6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a375d195483ad8d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.tip
    ([0xb9bbd6ce5a365d215373b18d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e])) (.tip ([0xb9bbd6ce5a365d215373b18d8e]))) (.fork (.tip
    ([0xb9bbd6cd9a375ce55483b18d8e])) (.tip ([0xb9bbd6cdda395cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6ce5a365cdd5463b20d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e]))) (.tip
    ([0xb9bbd6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6d21a365ce55463adcd8e]))
    (.tip ([0xb9bbd6cd9a375ce55463b20d8e]))) (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6d19a375ce55483ad8d8e])) (.tip ([0xb9bbd6cdda395d215363b18d8e]))) (.tip
    ([0xb9bbd6d19a365ce55483adcd8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip ([0xb9bbd6cd9a375ce55463b20d8e]))) (.fork (.tip
    ([0xb9bbd6d21a375ce55363b18d8e])) (.tip ([0xb9bbd6cdda485ce55363b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e])) (.tip ([0xb9bbd6cdda395d215363b18d8e]))) (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))
    (.tip ([0xb9bbd6cd9a375ce55463b20d8e]))) (.tip ([0xb9bbd6cd9a375d195483ae4d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cd9a375d215463ae4d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.tip
    ([0xb9bbd6ce5a365d215373b18d8e])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d21a365ce55463adcd8e])) (.tip ([0xb9bbd6cd9a375d215393b18d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a375d215363b18d8e])) (.tip ([0xb9bbd6cdda365d195483ae4d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6d21a375ce55463ad8d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e]))) (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a365d215373b18d8e]))
    (.tip ([0xb9bbd6cdda395d215463ad8d8e]))) (.fork (.tip ([0xb9bbd6cdda395d195483ad8d8e])) (.tip
    ([0xb9bbd6cdda485ce55363b18d8e])))) (.fork (.fork (.tip ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip
    ([0xb9bbd6cd9a375ce55483b18d8e]))) (.tip ([0xb9bbd6cdda365d215393b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xb9bbd6ce5a465d215373ad8d8e])) (.tip ([0xb9bbd6ce5a375d215363b18d8e])))
    (.fork (.tip ([0xb9bbd6cdda365d215463ae4d8e])) (.tip ([0xb9bbd6cd9a375ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xb9bbd6ce5a365d195483adcd8e])) (.tip ([0xb9bbd6d21a375ce55463ad8d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda365ce55483b18d8e]))
    (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))) (.tip ([0xb9bbd6ce5a485cdd5363b18d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda465ce55483ad8d8e])) (.tip ([0xb9bbd6ce5a485cdd5363b18d8e]))) (.tip
    ([0xb9bbd6cdda395d215463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e])) (.tip ([0xb9bbd6cd9a375d215393b18d8e]))) (.fork (.tip
    ([0xb9bbd6cdda365d195483ae4d8e])) (.tip ([0xb9bbd6cd9a375ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6ce5a485cdd5463ad8d8e])) (.tip ([0xb9bbd6d21a365ce55373b18d8e]))) (.tip
    ([0xb9bbd6cdda365d195483ae4d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375d215363b18d8e]))
    (.tip ([0xb9bbd6ce5a365cdd5463b20d8e]))) (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a365cdd5463b20d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e]))) (.tip
    ([0xb9bbd6cdda485ce55363b18d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6cdda365ce55483b18d8e])) (.tip ([0xb9bbd6cd9a375d215463ae4d8e]))) (.fork (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])) (.tip ([0xb9bbd6d21a375ce55363b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6d19a375d215393ad8d8e])) (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip
    ([0xb9bbd6ce5a365d195483adcd8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))
    (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip ([0xb9bbd6ce5a375d195483ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a365cdd5463b20d8e])) (.tip ([0xb9bbd6d21a375ce55363b18d8e]))) (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a375d215363b18d8e])) (.tip ([0xb9bbd6cdda465ce55483ad8d8e]))) (.fork (.tip
    ([0xb9bbd6cd9a375d215463ae4d8e])) (.tip ([0xb9bbd6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6d21a365ce55463adcd8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e]))) (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda395d215463ad8d8e]))
    (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda465ce55483ad8d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a485cdd5463ad8d8e])) (.tip ([0xb9bbd6d21a375ce55363b18d8e]))) (.fork (.tip
    ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6d21a465ce55373ad8d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.tip
    ([0xb9bbd6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6d21a465ce55373ad8d8e]))
    (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip ([0xb9bbd6cdda465d215393ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a375cd95483b18d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.tip
    ([0xb9bbd6ce5a485cdd5363b18d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6cdda465d215393ad8d8e])) (.tip ([0xb9bbd6cd9a375ce55483b18d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a375cd95483b18d8e])) (.tip ([0xb9bbd6cdda395cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cd9a375d215393b18d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e]))) (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a365cdd5463b20d8e]))
    (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a465cdd5483ad8d8e])) (.tip ([0xb9bbd6cdda395d215363b18d8e]))) (.tip
    ([0xb9bbd6cdda395d215463ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6ce5a365d215463adcd8e]))) (.fork (.tip
    ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6ce5a485cdd5363b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375cd95463b20d8e]))
    (.tip ([0xb9bbd6ce5a375cd95463b20d8e]))) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6cdda395cd95483b18d8e]))) (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e])))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0xb9bbd6d19a365ce55483adcd8e])) (.tip ([0xb9bbd6cdda465ce55483ad8d8e])))
    (.fork (.tip ([0xb9bbd6cdda395d215463ad8d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e])))) (.fork
    (.fork (.tip ([0xb9bbd6cdda395cd95463b20d8e])) (.tip ([0xb9bbd6cdda395cd95463b20d8e]))) (.tip
    ([0xb9bbd6cdda365ce55483b18d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda395d215363b18d8e]))
    (.tip ([0xb9bbd6d21a375ce55463ad8d8e]))) (.fork (.tip ([0xb9bbd6cdda395d215463ad8d8e])) (.tip
    ([0xb9bbd6ce5a375d215363b18d8e])))) (.fork (.fork (.tip ([0xb9bbd6cdda365ce55463b20d8e])) (.tip
    ([0xb9bbd6cdda365ce55483b18d8e]))) (.tip ([0xb9bbd6ce5a365d195483adcd8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xb9bbd6d19a375d215393ad8d8e])) (.tip ([0xb9bbd6cd9a375ce55483b18d8e])))
    (.fork (.tip ([0xb9bbd6cdda395cd95483b18d8e])) (.tip ([0xb9bbd6cd9a375ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xb9bbd6cdda365d215393b18d8e])) (.tip ([0xb9bbd6cd9a375ce55483b18d8e]))) (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda395cd95463b20d8e]))
    (.tip ([0xb9bbd6cdda395d215463ad8d8e]))) (.tip ([0xb9bbd6cdda365d215463ae4d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a465cdd5483ad8d8e])) (.tip ([0xb9bbd6d21a375ce55363b18d8e]))) (.tip
    ([0xb9bbd6ce5a485cdd5463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a365d215373b18d8e])) (.tip ([0xb9bbd6d21a375ce55463ad8d8e]))) (.fork (.tip
    ([0xb9bbd6cdda365d215463ae4d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6ce5a485cdd5463ad8d8e])) (.tip ([0xb9bbd6ce5a485cdd5363b18d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))
    (.tip ([0xb9bbd6ce5a375cd95463b20d8e]))) (.tip ([0xb9bbd6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a365cdd5483b18d8e])) (.tip ([0xb9bbd6cdda395cd95483b18d8e]))) (.tip
    ([0xb9bbd6ce5a465cdd5483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip ([0xb9bbd6d21a365ce55373b18d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])) (.tip ([0xb9bbd6cdda395cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda395d215463ad8d8e])) (.tip ([0xb9bbd6cdda365d215463ae4d8e]))) (.tip
    ([0xb9bbd6cdda365ce55483b18d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375d195483ad8d8e]))
    (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip ([0xb9bbd6cd9a375d195483ae4d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda365ce55483b18d8e])) (.tip ([0xb9bbd6cdda395d215363b18d8e]))) (.tip
    ([0xb9bbd6ce5a485cdd5363b18d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a365d215373b18d8e])) (.tip ([0xb9bbd6cdda465ce55483ad8d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip ([0xb9bbd6cdda365d215463ae4d8e]))) (.tip
    ([0xb9bbd6ce5a375cd95483b18d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6d21a375ce55363b18d8e]))
    (.tip ([0xb9bbd6cdda365d215463ae4d8e]))) (.fork (.tip ([0xb9bbd6cdda395d215463ad8d8e])) (.tip
    ([0xb9bbd6d21a375ce55363b18d8e])))) (.fork (.fork (.tip ([0xb9bbd6ce5a485cdd5463ad8d8e])) (.tip
    ([0xb9bbd6cdda365ce55483b18d8e]))) (.tip ([0xb9bbd6cdda395d215363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xb9bbd6cdda465d215393ad8d8e])) (.tip ([0xb9bbd6cdda395d215363b18d8e])))
    (.fork (.tip ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))) (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda395d215463ad8d8e]))
    (.tip ([0xb9bbd6d21a375ce55463ad8d8e]))) (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a365cdd5483b18d8e])) (.tip ([0xb9bbd6cdda395cd95483b18d8e]))) (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e])) (.tip ([0xb9bbd6cdda365d215393b18d8e]))) (.fork (.tip
    ([0xb9bbd6cd9a375ce55483b18d8e])) (.tip ([0xb9bbd6cdda395cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e]))) (.tip
    ([0xb9bbd6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6d21a375ce55463ad8d8e]))
    (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip ([0xb9bbd6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda465ce55483ad8d8e])) (.tip ([0xb9bbd6ce5a375d215363b18d8e]))) (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a485cdd5463ad8d8e])) (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.fork (.tip
    ([0xb9bbd6cdda485ce55363b18d8e])) (.tip ([0xb9bbd6ce5a485cdd5363b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda465d215393ad8d8e])) (.tip ([0xb9bbd6ce5a375d215363b18d8e]))) (.tip
    ([0xb9bbd6cdda465d215393ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda395d215463ad8d8e]))
    (.tip ([0xb9bbd6cd9a375ce55463b20d8e]))) (.tip ([0xb9bbd6cdda365d195483ae4d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a365cdd5483b18d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a365d215463adcd8e])) (.tip ([0xb9bbd6cdda365d215393b18d8e]))) (.fork (.tip
    ([0xb9bbd6cdda395d215363b18d8e])) (.tip ([0xb9bbd6cdda365d195483ae4d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda465d215393ad8d8e]))
    (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))) (.fork (.tip ([0xb9bbd6ce5a375d195483ad8d8e])) (.tip
    ([0xb9bbd6ce5a485cdd5363b18d8e])))) (.fork (.fork (.tip ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip
    ([0xb9bbd6cdda365ce55483b18d8e]))) (.tip ([0xb9bbd6ce5a485cdd5463ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xb9bbd6d19a365d215393adcd8e])) (.tip ([0xb9bbd6cdda485ce55363b18d8e])))
    (.fork (.tip ([0xb9bbd6cdda395d215463ad8d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xb9bbd6d21a365ce55463adcd8e])) (.tip ([0xb9bbd6d21a375ce55463ad8d8e]))) (.tip
    ([0xb9bbd6cdda365d195483ae4d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda365ce55483b18d8e]))
    (.tip ([0xb9bbd6d21a375ce55463ad8d8e]))) (.tip ([0xb9bbd6ce5a485cdd5463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a465cdd5483ad8d8e])) (.tip ([0xb9bbd6d21a375ce55363b18d8e]))) (.tip
    ([0xb9bbd6ce5a375d215463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))) (.fork (.tip
    ([0xb9bbd6cdda365d215463ae4d8e])) (.tip ([0xb9bbd6cdda395cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda395cd95463b20d8e])) (.tip ([0xb9bbd6cdda365d215393b18d8e]))) (.tip
    ([0xb9bbd6ce5a365d195483adcd8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda395cd95463b20d8e]))
    (.tip ([0xb9bbd6cdda395cd95463b20d8e]))) (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e]))) (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d21a365ce55373b18d8e])) (.tip ([0xb9bbd6cdda365d215463ae4d8e]))) (.fork (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])) (.tip ([0xb9bbd6cdda485ce55363b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda365d215393b18d8e])) (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375d195483ad8d8e]))
    (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip ([0xb9bbd6cd9a375ce55483b18d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda365ce55463b20d8e])) (.tip ([0xb9bbd6d21a375ce55363b18d8e]))) (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])) (.tip ([0xb9bbd6d19a375ce55483ad8d8e]))) (.fork (.tip
    ([0xb9bbd6cd9a375d215463ae4d8e])) (.tip ([0xb9bbd6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6d21a375ce55463ad8d8e])) (.tip ([0xb9bbd6cdda395d215463ad8d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))
    (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.fork (.tip ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip
    ([0xb9bbd6cdda485ce55363b18d8e])))) (.fork (.fork (.tip ([0xb9bbd6cdda465ce55483ad8d8e])) (.tip
    ([0xb9bbd6cd9a375ce55483b18d8e]))) (.tip ([0xb9bbd6d21a465ce55373ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xb9bbd6ce5a465cdd5483ad8d8e])) (.tip ([0xb9bbd6cdda365d215393b18d8e])))
    (.fork (.tip ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xb9bbd6ce5a465d215373ad8d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a465d215373ad8d8e]))
    (.tip ([0xb9bbd6cd9a375ce55463b20d8e]))) (.tip ([0xb9bbd6ce5a465d215373ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda395d195483ad8d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.tip
    ([0xb9bbd6d21a365ce55373b18d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6cdda465d215393ad8d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a375cd95483b18d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6d19a365ce55483adcd8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e]))) (.tip
    ([0xb9bbd6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375cd95463b20d8e]))
    (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip ([0xb9bbd6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a465cdd5483ad8d8e])) (.tip ([0xb9bbd6ce5a375d215363b18d8e]))) (.tip
    ([0xb9bbd6ce5a375d215463ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6cdda395d215463ad8d8e])) (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))) (.fork (.tip
    ([0xb9bbd6cdda395d215363b18d8e])) (.tip ([0xb9bbd6ce5a485cdd5363b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])) (.tip ([0xb9bbd6ce5a365d215373b18d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375cd95463b20d8e]))
    (.tip ([0xb9bbd6ce5a365cdd5463b20d8e]))) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a365d215463adcd8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e]))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0xb9bbd6d19a365d215393adcd8e])) (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a365d215463adcd8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda395cd95463b20d8e])) (.tip ([0xb9bbd6cdda395cd95463b20d8e]))) (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda465d215393ad8d8e]))
    (.tip ([0xb9bbd6d21a365ce55463adcd8e]))) (.fork (.tip ([0xb9bbd6ce5a375d195483ad8d8e])) (.tip
    ([0xb9bbd6ce5a485cdd5363b18d8e])))) (.fork (.fork (.tip ([0xb9bbd6d21a375ce55463ad8d8e])) (.tip
    ([0xb9bbd6cdda395d215363b18d8e]))) (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xb9bbd6d19a375d215393ad8d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e])))
    (.fork (.tip ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6cd9a375ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xb9bbd6cdda365d215393b18d8e])) (.tip ([0xb9bbd6cdda395d215463ad8d8e]))) (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda365ce55483b18d8e]))
    (.tip ([0xb9bbd6d21a375ce55463ad8d8e]))) (.tip ([0xb9bbd6cdda395d215363b18d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a365cdd5483b18d8e])) (.tip ([0xb9bbd6d21a375ce55363b18d8e]))) (.tip
    ([0xb9bbd6ce5a485cdd5463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a465d215373ad8d8e])) (.tip ([0xb9bbd6d21a375ce55463ad8d8e]))) (.fork (.tip
    ([0xb9bbd6cdda365d215463ae4d8e])) (.tip ([0xb9bbd6cdda395cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6ce5a365cdd5463b20d8e])) (.tip ([0xb9bbd6cdda365d215393b18d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375cd95463b20d8e]))
    (.tip ([0xb9bbd6cdda395cd95463b20d8e]))) (.tip ([0xb9bbd6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d21a465ce55373ad8d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a365d195483adcd8e])) (.tip ([0xb9bbd6cdda485ce55363b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda365d215393b18d8e])) (.tip ([0xb9bbd6cd9a375ce55463b20d8e]))) (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a465cdd5483ad8d8e]))
    (.tip ([0xb9bbd6cdda395cd95463b20d8e]))) (.tip ([0xb9bbd6cd9a375d195483ae4d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda365d215463ae4d8e])) (.tip ([0xb9bbd6cdda395d215363b18d8e]))) (.tip
    ([0xb9bbd6cdda365ce55483b18d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6cdda465ce55483ad8d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a365d215373b18d8e])) (.tip ([0xb9bbd6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6d21a375ce55463ad8d8e])) (.tip ([0xb9bbd6ce5a365cdd5463b20d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))
    (.tip ([0xb9bbd6cd9a375ce55463b20d8e]))) (.fork (.tip ([0xb9bbd6cdda395d215463ad8d8e])) (.tip
    ([0xb9bbd6cd9a375ce55483b18d8e])))) (.fork (.fork (.tip ([0xb9bbd6cdda465ce55483ad8d8e])) (.tip
    ([0xb9bbd6cdda365d195483ae4d8e]))) (.tip ([0xb9bbd6cdda485ce55363b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xb9bbd6ce5a465cdd5483ad8d8e])) (.tip ([0xb9bbd6cdda365d215393b18d8e])))
    (.fork (.tip ([0xb9bbd6ce5a365d215463adcd8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xb9bbd6ce5a365d215373b18d8e])) (.tip ([0xb9bbd6cd9a375d215393b18d8e]))) (.tip
    ([0xb9bbd6cdda365d195483ae4d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda395d215463ad8d8e]))
    (.tip ([0xb9bbd6d21a375ce55463ad8d8e]))) (.tip ([0xb9bbd6ce5a465d215373ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda395d195483ad8d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.tip
    ([0xb9bbd6ce5a365d215373b18d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a465d215373ad8d8e])) (.tip ([0xb9bbd6cdda365d215393b18d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a365d195483adcd8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda365ce55463b20d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.tip
    ([0xb9bbd6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6d21a365ce55463adcd8e]))
    (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip ([0xb9bbd6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda465ce55483ad8d8e])) (.tip ([0xb9bbd6ce5a375d215363b18d8e]))) (.tip
    ([0xb9bbd6d19a365ce55483adcd8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a485cdd5363b18d8e])) (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.fork (.tip
    ([0xb9bbd6cdda365ce55483b18d8e])) (.tip ([0xb9bbd6ce5a375d215363b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e])) (.tip ([0xb9bbd6cdda365d195483ae4d8e]))) (.tip
    ([0xb9bbd6ce5a465cdd5483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda395d215463ad8d8e]))
    (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip ([0xb9bbd6cd9a375d195483ae4d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cd9a375ce55463b20d8e])) (.tip ([0xb9bbd6ce5a365cdd5483b18d8e]))) (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a365d195483adcd8e])) (.tip ([0xb9bbd6cdda365d215393b18d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a375d215363b18d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip ([0xb9bbd6cdda365d215463ae4d8e]))) (.tip
    ([0xb9bbd6d19a365ce55483adcd8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda365d215393b18d8e]))
    (.tip ([0xb9bbd6cd9a375d215463ae4d8e]))) (.fork (.tip ([0xb9bbd6ce5a375d195483ad8d8e])) (.tip
    ([0xb9bbd6d21a375ce55363b18d8e])))) (.fork (.fork (.tip ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip
    ([0xb9bbd6cd9a375ce55483b18d8e]))) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))))) (.fork (.fork
    (.fork (.fork (.tip ([0xb9bbd6ce5a465d215373ad8d8e])) (.tip ([0xb9bbd6cdda395d215363b18d8e])))
    (.fork (.tip ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e])))) (.fork
    (.fork (.tip ([0xb9bbd6d19a375d215393ad8d8e])) (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))) (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda365ce55483b18d8e]))
    (.tip ([0xb9bbd6ce5a485cdd5463ad8d8e]))) (.tip ([0xb9bbd6ce5a375d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a465cdd5483ad8d8e])) (.tip ([0xb9bbd6ce5a485cdd5363b18d8e]))) (.tip
    ([0xb9bbd6cdda485ce55463ad8d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e])) (.tip ([0xb9bbd6cd9a375d215393b18d8e]))) (.fork (.tip
    ([0xb9bbd6cd9a375d195483ae4d8e])) (.tip ([0xb9bbd6cd9a375ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda485ce55463ad8d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a365d215463adcd8e]))
    (.tip ([0xb9bbd6ce5a365cdd5463b20d8e]))) (.tip ([0xb9bbd6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a375cd95463b20d8e])) (.tip ([0xb9bbd6cdda395cd95483b18d8e]))) (.tip
    ([0xb9bbd6ce5a485cdd5363b18d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a485cdd5463ad8d8e])) (.tip ([0xb9bbd6cdda365d215463ae4d8e]))) (.fork (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])) (.tip ([0xb9bbd6cdda485ce55363b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda465d215393ad8d8e])) (.tip ([0xb9bbd6ce5a375d215363b18d8e]))) (.tip
    ([0xb9bbd6ce5a365d195483adcd8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6d21a375ce55463ad8d8e]))
    (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip ([0xb9bbd6ce5a375d195483ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cd9a375d215393b18d8e])) (.tip ([0xb9bbd6cdda485ce55363b18d8e]))) (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])) (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))) (.fork (.tip
    ([0xb9bbd6cd9a375d215463ae4d8e])) (.tip ([0xb9bbd6cdda395d195483ad8d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6ce5a375cd95463b20d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.tip
    ([0xb9bbd6d19a375ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6d21a375ce55463ad8d8e]))
    (.tip ([0xb9bbd6ce5a375cd95463b20d8e]))) (.tip ([0xb9bbd6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda365ce55483b18d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.tip
    ([0xb9bbd6cdda485ce55463ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6ce5a485cdd5463ad8d8e])) (.tip ([0xb9bbd6d21a375ce55363b18d8e]))) (.fork (.tip
    ([0xb9bbd6d21a375ce55463ad8d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6d21a465ce55373ad8d8e])) (.tip ([0xb9bbd6cdda395cd95483b18d8e]))) (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6d21a465ce55373ad8d8e]))
    (.tip ([0xb9bbd6cdda485ce55463ad8d8e]))) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda395cd95483b18d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.tip
    ([0xb9bbd6cdda485ce55363b18d8e])))))) (.fork (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6d19a375d215393ad8d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.fork (.tip
    ([0xb9bbd6cdda395cd95483b18d8e])) (.tip ([0xb9bbd6cd9a375ce55483b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cd9a375d215393b18d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.tip
    ([0xb9bbd6ce5a365cdd5483b18d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6ce5a365cdd5463b20d8e]))
    (.tip ([0xb9bbd6cdda365ce55463b20d8e]))) (.tip ([0xb9bbd6cdda395d215463ad8d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6ce5a465cdd5483ad8d8e])) (.tip ([0xb9bbd6ce5a375d215363b18d8e]))) (.tip
    ([0xb9bbd6ce5a375d215463ad8d8e]))))) (.fork (.fork (.fork (.fork (.tip
    ([0xb9bbd6cdda395d215463ad8d8e])) (.tip ([0xb9bbd6d21a375ce55463ad8d8e]))) (.fork (.tip
    ([0xb9bbd6ce5a375d215463ad8d8e])) (.tip ([0xb9bbd6ce5a375d215363b18d8e])))) (.fork (.fork (.tip
    ([0xb9bbd6cdda395d195483ad8d8e])) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.tip
    ([0xb9bbd6ce5a375d195483ad8d8e])))) (.fork (.fork (.fork (.tip ([0xb9bbd6cdda395cd95463b20d8e]))
    (.tip ([0xb9bbd6cdda395cd95463b20d8e]))) (.tip ([0xb9bbd6cdda365ce55483b18d8e]))) (.fork (.fork
    (.tip ([0xb9bbd6cdda395d215463ad8d8e])) (.tip ([0xb9bbd6ce5a375cd95483b18d8e]))) (.tip
    ([0xb9bbd6cdda465ce55483ad8d8e])))))))))))) r)
  newPairs j := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x4669215393af4d88])) (.tip ([0x4668e55483af4d88]))) (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3968f55463b20d88]))) (.tip ([0x39692153d3b18d88])))) (.fork
    (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x3d68e55463b20d88]))) (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x3d68e55483b18d88]))) (.tip ([0x3d68e55483b18d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3969215463af4d88]))) (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x3d69215393b18d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3d69215463ae4d88])))) (.fork
    (.fork (.fork (.tip ([0x39692153d3b18d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3d68e55483b18d88]))) (.tip ([0x4668e55483af4d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3969215463af4d88]))) (.fork
    (.tip ([0x3968f55483b18d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x4868e55463af4d88]))) (.tip ([0x3969215463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3d68e55463b20d88])) (.tip ([0x3d69215393b18d88]))) (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x39692153d3b18d88])))) (.fork (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x3d69215463ae4d88]))) (.tip ([0x3969195483af4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4669215393af4d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3d69215393b18d88]))) (.tip ([0x3d69215463ae4d88])))) (.fork
    (.fork (.fork (.tip ([0x4868e55463af4d88])) (.tip ([0x3969215463af4d88]))) (.tip
    ([0x3969195483af4d88]))) (.fork (.fork (.tip ([0x4868e55463af4d88])) (.tip
    ([0x3d68e55483b18d88]))) (.tip ([0x3d69195483ae4d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3969195483af4d88])) (.tip ([0x3968f55483b18d88]))) (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3969195483af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x4868e55463af4d88]))) (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x39692153d3b18d88])))) (.fork (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3968f55463b20d88]))) (.tip ([0x3d69195483ae4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4669215393af4d88])) (.tip ([0x3968f55463b20d88]))) (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x4868e55463af4d88])) (.tip ([0x3968f55463b20d88]))) (.tip ([0x3968f55463b20d88])))) (.fork
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3d68e55463b20d88]))) (.tip
    ([0x3d68e55463b20d88]))) (.fork (.fork (.tip ([0x4868e55463af4d88])) (.tip
    ([0x3d69215393b18d88]))) (.tip ([0x4668e55483af4d88])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x39692153d3b18d88])) (.tip ([0x4668e55483af4d88]))) (.fork (.tip
    ([0x3d69195483ae4d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3968f55463b20d88]))) (.tip ([0x3d69215463ae4d88])))) (.fork
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x39692153d3b18d88]))) (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x4868e55463af4d88])) (.tip ([0x3d69215393b18d88]))) (.tip ([0x3968f55483b18d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip ([0x4668e55483af4d88]))) (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x3d68e55483b18d88]))) (.tip ([0x4669215393af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3968f55463b20d88]))) (.tip
    ([0x3d69195483ae4d88]))) (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip
    ([0x3d69215393b18d88]))) (.tip ([0x3d69195483ae4d88])))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3969195483af4d88]))) (.fork (.tip
    ([0x4668e55483af4d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3969195483af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3d69195483ae4d88])) (.tip ([0x39692153d3b18d88])))) (.fork (.fork (.tip
    ([0x4669215393af4d88])) (.tip ([0x3969215463af4d88]))) (.tip ([0x3d69195483ae4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4668e55483af4d88])) (.tip ([0x3969215463af4d88]))) (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x4868e55463af4d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3968f55463b20d88])))) (.fork
    (.fork (.fork (.tip ([0x3d69215393b18d88])) (.tip ([0x3d69215463ae4d88]))) (.tip
    ([0x3969215463af4d88]))) (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip
    ([0x3d68e55483b18d88]))) (.tip ([0x3969195483af4d88])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x3d69195483ae4d88])) (.tip ([0x3968f55463b20d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3969215463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x4668e55483af4d88])) (.tip ([0x39692153d3b18d88])))) (.fork (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x4668e55483af4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x4868e55463af4d88])) (.tip ([0x3d69215393b18d88]))) (.tip ([0x4669215393af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x3d68e55463b20d88]))) (.tip
    ([0x3969195483af4d88]))) (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip
    ([0x3d68e55483b18d88]))) (.tip ([0x3d69195483ae4d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x4668e55483af4d88])) (.tip ([0x3969195483af4d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x4868e55463af4d88]))) (.tip ([0x3969215463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x4868e55463af4d88])) (.tip ([0x3968f55463b20d88]))) (.fork (.tip
    ([0x3d69195483ae4d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x4868e55463af4d88]))) (.tip ([0x3d68e55483b18d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4669215393af4d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3968f55483b18d88]))) (.tip ([0x3d69215463ae4d88])))) (.fork
    (.fork (.fork (.tip ([0x4868e553d3b18d88])) (.tip ([0x4868e55463af4d88]))) (.tip
    ([0x3d68e55463b20d88]))) (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip
    ([0x3d68e55483b18d88]))) (.tip ([0x4668e55483af4d88])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x39692153d3b18d88])) (.tip ([0x4668e55483af4d88]))) (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3968f55463b20d88]))) (.tip ([0x3d69215463ae4d88])))) (.fork
    (.fork (.fork (.tip ([0x39692153d3b18d88])) (.tip ([0x3d69215393b18d88]))) (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3d69215393b18d88]))) (.tip ([0x4668e55483af4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip ([0x4668e55483af4d88]))) (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x3968f55483b18d88]))) (.tip ([0x3d69195483ae4d88])))) (.fork
    (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x3968f55463b20d88]))) (.tip
    ([0x3d69195483ae4d88]))) (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip
    ([0x39692153d3b18d88]))) (.tip ([0x3969195483af4d88]))))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.fork (.tip ([0x4668e55483af4d88])) (.tip ([0x3d69195483ae4d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3969215463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x3d69215393b18d88]))) (.fork (.tip
    ([0x3d69195483ae4d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x4868e55463af4d88])) (.tip ([0x3969215463af4d88]))) (.tip ([0x3969195483af4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4668e55483af4d88])) (.tip ([0x3d69215463ae4d88]))) (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3969215463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x4868e553d3b18d88]))) (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3968f55483b18d88]))) (.tip ([0x3968f55483b18d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip ([0x3d68e55463b20d88]))) (.fork
    (.tip ([0x3969195483af4d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3969215463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x4868e55463af4d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x3d69215393b18d88])))) (.fork (.fork (.tip
    ([0x3d69195483ae4d88])) (.tip ([0x3d69215463ae4d88]))) (.tip ([0x4668e55483af4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x39692153d3b18d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x39692153d3b18d88]))) (.tip ([0x3969215463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3d68e55463b20d88])) (.tip ([0x3d69215463ae4d88]))) (.tip
    ([0x3969195483af4d88]))) (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip
    ([0x3968f55483b18d88]))) (.tip ([0x3969195483af4d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x4669215393af4d88])) (.tip ([0x3969195483af4d88]))) (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3969215463af4d88]))) (.tip ([0x3d69195483ae4d88])))) (.fork
    (.fork (.fork (.tip ([0x3d68e55463b20d88])) (.tip ([0x4868e55463af4d88]))) (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3d68e55483b18d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4669215393af4d88])) (.tip ([0x3968f55463b20d88]))) (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3968f55463b20d88]))) (.tip ([0x3968f55483b18d88])))) (.fork
    (.fork (.fork (.tip ([0x4669215393af4d88])) (.tip ([0x3d68e55463b20d88]))) (.tip
    ([0x4868e55463af4d88]))) (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip
    ([0x3d68e55483b18d88]))) (.tip ([0x3969195483af4d88])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x4868e553d3b18d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3d69195483ae4d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3d69215463ae4d88])))) (.fork
    (.fork (.fork (.tip ([0x3d69215463ae4d88])) (.tip ([0x39692153d3b18d88]))) (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x4868e55463af4d88])) (.tip ([0x39692153d3b18d88]))) (.tip ([0x3d69195483ae4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip ([0x39692153d3b18d88]))) (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x4868e553d3b18d88])) (.tip ([0x3968f55483b18d88]))) (.tip ([0x3d69195483ae4d88])))) (.fork
    (.fork (.fork (.tip ([0x4868e55463af4d88])) (.tip ([0x3968f55463b20d88]))) (.tip
    ([0x3d69195483ae4d88]))) (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip
    ([0x39692153d3b18d88]))) (.tip ([0x3d69195483ae4d88])))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.fork (.tip ([0x4868e55463af4d88])) (.tip ([0x3d69195483ae4d88]))) (.fork (.tip
    ([0x4668e55483af4d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3d69195483ae4d88])))) (.fork
    (.fork (.fork (.tip ([0x4868e553d3b18d88])) (.tip ([0x3d68e55463b20d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x4669215393af4d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3d69195483ae4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4669215393af4d88])) (.tip ([0x3969215463af4d88]))) (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3968f55463b20d88]))) (.tip ([0x3969215463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x4669215393af4d88])) (.tip ([0x3d68e55463b20d88]))) (.tip
    ([0x3d68e55463b20d88]))) (.fork (.fork (.tip ([0x3d68e55463b20d88])) (.tip
    ([0x3d68e55483b18d88]))) (.tip ([0x3d68e55483b18d88])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x3d69195483ae4d88])) (.tip ([0x3968f55463b20d88]))) (.fork (.tip
    ([0x4668e55483af4d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3969215463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3d69215463ae4d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x4868e55463af4d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3968f55483b18d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x39692153d3b18d88])) (.tip ([0x4668e55483af4d88]))) (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x4868e55463af4d88])) (.tip ([0x3d68e55483b18d88]))) (.tip ([0x3969215463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3968f55463b20d88]))) (.tip
    ([0x3d69195483ae4d88]))) (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip
    ([0x3d68e55483b18d88]))) (.tip ([0x3969195483af4d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x4868e55463af4d88])) (.tip ([0x3d69215463ae4d88]))) (.fork (.tip
    ([0x4668e55483af4d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3969215463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x3d68e55463b20d88]))) (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x3d69215393b18d88])))) (.fork (.fork (.tip
    ([0x3d69195483ae4d88])) (.tip ([0x3968f55463b20d88]))) (.tip ([0x3969195483af4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3d69215393b18d88])) (.tip ([0x4868e553d3b18d88]))) (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x39692153d3b18d88]))) (.tip ([0x3969215463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x4868e55463af4d88])) (.tip ([0x3d69215463ae4d88]))) (.tip
    ([0x4868e55463af4d88]))) (.fork (.fork (.tip ([0x3d68e55463b20d88])) (.tip
    ([0x3d68e55483b18d88]))) (.tip ([0x3968f55483b18d88])))))) (.fork (.fork (.fork (.fork (.fork
    (.tip ([0x4868e553d3b18d88])) (.tip ([0x4668e55483af4d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3d69215393b18d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3969215463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3d69215393b18d88])) (.tip ([0x3d69215393b18d88]))) (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x39692153d3b18d88]))) (.tip ([0x4668e55483af4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4668e55483af4d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x3d68e55483b18d88]))) (.tip ([0x3d68e55483b18d88])))) (.fork
    (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x3968f55463b20d88]))) (.tip
    ([0x3d69215393b18d88]))) (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip
    ([0x4868e553d3b18d88]))) (.tip ([0x4668e55483af4d88])))))))))) j)
  srcPairs i := readPairs (Store.get (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x4669215393af4d88])) (.tip ([0x4668e55483af4d88]))) (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x4668e55483af4d88])))) (.fork (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x39692153d3b18d88]))) (.fork (.tip ([0x3968f55483b18d88]))
    (.tip ([0x3d68e55463b20d88]))))) (.fork (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip
    ([0x3d68e55463b20d88]))) (.fork (.tip ([0x4668e55483af4d88])) (.tip ([0x4868e553d3b18d88]))))
    (.fork (.fork (.tip ([0x4868e553d3b18d88])) (.tip ([0x4868e55463af4d88]))) (.tip
    ([0x3968f55483b18d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x39692153d3b18d88])) (.tip
    ([0x4868e55463af4d88]))) (.fork (.tip ([0x3d69215393b18d88])) (.tip ([0x3968f55483b18d88]))))
    (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip ([0x3d69215463ae4d88]))) (.tip
    ([0x3d69215463ae4d88])))) (.fork (.fork (.fork (.tip ([0x3d69215463ae4d88])) (.tip
    ([0x39692153d3b18d88]))) (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x3d68e55483b18d88]))))
    (.fork (.fork (.tip ([0x4868e553d3b18d88])) (.tip ([0x39692153d3b18d88]))) (.tip
    ([0x4668e55483af4d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x4668e55483af4d88]))
    (.tip ([0x3d68e55483b18d88]))) (.fork (.tip ([0x39692153d3b18d88])) (.tip
    ([0x3968f55463b20d88])))) (.fork (.fork (.tip ([0x39692153d3b18d88])) (.tip
    ([0x3968f55483b18d88]))) (.tip ([0x4868e55463af4d88])))) (.fork (.fork (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x3d69215463ae4d88]))) (.fork (.tip ([0x3969215463af4d88]))
    (.tip ([0x3969215463af4d88])))) (.fork (.fork (.tip ([0x4868e553d3b18d88])) (.tip
    ([0x3d68e55483b18d88]))) (.tip ([0x3d68e55483b18d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x3d69215463ae4d88]))) (.fork (.tip ([0x4669215393af4d88]))
    (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip
    ([0x3969215463af4d88]))) (.tip ([0x4868e55463af4d88])))) (.fork (.fork (.fork (.tip
    ([0x4669215393af4d88])) (.tip ([0x3968f55483b18d88]))) (.fork (.tip ([0x3d68e55463b20d88]))
    (.tip ([0x3969195483af4d88])))) (.fork (.fork (.tip ([0x3d68e55463b20d88])) (.tip
    ([0x4868e55463af4d88]))) (.tip ([0x3969195483af4d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x4868e553d3b18d88])) (.tip ([0x3968f55483b18d88]))) (.tip ([0x3d69215393b18d88])))) (.fork
    (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x4868e55463af4d88]))) (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x4868e55463af4d88])) (.tip ([0x3d68e55483b18d88]))) (.tip ([0x3968f55483b18d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x39692153d3b18d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x4868e55463af4d88]))) (.tip ([0x3d68e55483b18d88])))) (.fork
    (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip ([0x39692153d3b18d88]))) (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x3969215463af4d88])))) (.fork (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x3968f55463b20d88]))) (.tip ([0x3969195483af4d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x4669215393af4d88])) (.tip ([0x3969195483af4d88]))) (.fork
    (.tip ([0x4668e55483af4d88])) (.tip ([0x3d69195483ae4d88])))) (.fork (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x39692153d3b18d88]))) (.tip ([0x39692153d3b18d88])))) (.fork
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3968f55483b18d88]))) (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3969215463af4d88]))) (.tip ([0x4868e55463af4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3d69215393b18d88])) (.tip ([0x3d69195483ae4d88]))) (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3969195483af4d88])))) (.fork (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x3969215463af4d88]))) (.tip ([0x3969215463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x4868e55463af4d88])) (.tip ([0x4669215393af4d88]))) (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x39692153d3b18d88])))) (.fork (.fork (.tip
    ([0x3d69195483ae4d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x4868e553d3b18d88]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x4669215393af4d88])) (.tip
    ([0x3d69215463ae4d88]))) (.fork (.tip ([0x39692153d3b18d88])) (.tip ([0x3969215463af4d88]))))
    (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip ([0x3968f55463b20d88]))) (.tip
    ([0x3d69195483ae4d88])))) (.fork (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip
    ([0x3969215463af4d88]))) (.fork (.tip ([0x3d69215463ae4d88])) (.tip ([0x3969215463af4d88]))))
    (.fork (.fork (.tip ([0x39692153d3b18d88])) (.tip ([0x4668e55483af4d88]))) (.tip
    ([0x39692153d3b18d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip
    ([0x3d68e55483b18d88]))) (.fork (.tip ([0x3969195483af4d88])) (.tip ([0x3d68e55483b18d88]))))
    (.fork (.fork (.tip ([0x4868e553d3b18d88])) (.tip ([0x39692153d3b18d88]))) (.tip
    ([0x39692153d3b18d88])))) (.fork (.fork (.fork (.tip ([0x3d69215463ae4d88])) (.tip
    ([0x4668e55483af4d88]))) (.fork (.tip ([0x3d69215463ae4d88])) (.tip ([0x3d68e55483b18d88]))))
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3d68e55483b18d88]))) (.tip
    ([0x3d68e55483b18d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x4669215393af4d88]))
    (.tip ([0x3d68e55463b20d88]))) (.fork (.tip ([0x3969215463af4d88])) (.tip
    ([0x3968f55483b18d88])))) (.fork (.fork (.tip ([0x3d68e55463b20d88])) (.tip
    ([0x4668e55483af4d88]))) (.tip ([0x4668e55483af4d88])))) (.fork (.fork (.fork (.tip
    ([0x4668e55483af4d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip ([0x4668e55483af4d88]))
    (.tip ([0x3968f55463b20d88])))) (.fork (.fork (.tip ([0x4868e553d3b18d88])) (.tip
    ([0x3d68e55483b18d88]))) (.tip ([0x3968f55483b18d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x39692153d3b18d88]))) (.fork (.tip ([0x3d69215393b18d88]))
    (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip ([0x3d69195483ae4d88])) (.tip
    ([0x3d68e55463b20d88]))) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x3d68e55463b20d88]))) (.fork (.tip ([0x4668e55483af4d88]))
    (.tip ([0x3d68e55463b20d88])))) (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip
    ([0x3d69215393b18d88]))) (.tip ([0x4668e55483af4d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3d68e55463b20d88])) (.tip ([0x3d68e55463b20d88]))) (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3969215463af4d88])))) (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x4868e55463af4d88]))) (.tip ([0x3969215463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip ([0x3969215463af4d88]))) (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x3969195483af4d88])))) (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3d69215393b18d88]))) (.tip ([0x3d69215393b18d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4868e55463af4d88])) (.tip ([0x3969215463af4d88]))) (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3969215463af4d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3d69195483ae4d88]))) (.tip ([0x4669215393af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip ([0x3969195483af4d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x4868e55463af4d88])) (.tip ([0x3d69215393b18d88]))) (.tip ([0x39692153d3b18d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip ([0x4668e55483af4d88]))) (.fork
    (.tip ([0x3d68e55483b18d88])) (.tip ([0x39692153d3b18d88])))) (.fork (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x3d69195483ae4d88]))) (.tip ([0x4868e55463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3969215463af4d88]))) (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3d68e55463b20d88])))) (.fork (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x39692153d3b18d88]))) (.tip ([0x39692153d3b18d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x39692153d3b18d88])) (.tip ([0x3d69215463ae4d88]))) (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x3969195483af4d88])))) (.fork (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3968f55463b20d88]))) (.tip ([0x3969195483af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x39692153d3b18d88]))) (.tip ([0x3968f55483b18d88])))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3d68e55463b20d88])) (.tip
    ([0x3968f55463b20d88]))) (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3969215463af4d88]))))
    (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip ([0x4668e55483af4d88]))) (.tip
    ([0x3d68e55483b18d88])))) (.fork (.fork (.fork (.tip ([0x3d69195483ae4d88])) (.tip
    ([0x3d68e55463b20d88]))) (.fork (.tip ([0x3d69215463ae4d88])) (.tip ([0x4868e55463af4d88]))))
    (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip ([0x3969195483af4d88]))) (.tip
    ([0x3d68e55483b18d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3d69215463ae4d88])) (.tip
    ([0x39692153d3b18d88]))) (.fork (.tip ([0x4668e55483af4d88])) (.tip ([0x4868e55463af4d88]))))
    (.fork (.fork (.tip ([0x3d69195483ae4d88])) (.tip ([0x4868e55463af4d88]))) (.tip
    ([0x3d68e55483b18d88])))) (.fork (.fork (.fork (.tip ([0x3d68e55463b20d88])) (.tip
    ([0x3d68e55483b18d88]))) (.fork (.tip ([0x3d69215463ae4d88])) (.tip ([0x4868e55463af4d88]))))
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3968f55483b18d88]))) (.tip
    ([0x4868e553d3b18d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3969195483af4d88]))
    (.tip ([0x4868e55463af4d88]))) (.fork (.tip ([0x3d68e55483b18d88])) (.tip
    ([0x3d68e55463b20d88])))) (.fork (.fork (.tip ([0x3d68e55463b20d88])) (.tip
    ([0x3d68e55483b18d88]))) (.tip ([0x3969215463af4d88])))) (.fork (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3968f55483b18d88]))) (.fork (.tip ([0x3969195483af4d88]))
    (.tip ([0x4669215393af4d88])))) (.fork (.fork (.tip ([0x3d68e55463b20d88])) (.tip
    ([0x39692153d3b18d88]))) (.tip ([0x4668e55483af4d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x3969195483af4d88]))) (.fork (.tip ([0x4868e553d3b18d88]))
    (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip
    ([0x39692153d3b18d88]))) (.tip ([0x4868e55463af4d88])))) (.fork (.fork (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3d69215393b18d88]))) (.fork (.tip ([0x3d68e55483b18d88]))
    (.tip ([0x3969215463af4d88])))) (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip
    ([0x3d68e55483b18d88]))) (.tip ([0x3969195483af4d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3d69215393b18d88])) (.tip ([0x39692153d3b18d88]))) (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x4868e55463af4d88])))) (.fork (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x3d68e55483b18d88]))) (.tip ([0x3d68e55463b20d88])))) (.fork
    (.fork (.fork (.tip ([0x39692153d3b18d88])) (.tip ([0x4868e55463af4d88]))) (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3969215463af4d88])))) (.fork (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3d69215463ae4d88]))) (.tip ([0x3969195483af4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3d69215393b18d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x4669215393af4d88])))) (.fork (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x3969215463af4d88]))) (.tip ([0x4669215393af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3d68e55463b20d88])) (.tip ([0x3d69215393b18d88]))) (.fork (.tip
    ([0x4868e553d3b18d88])) (.tip ([0x3969215463af4d88])))) (.fork (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x4868e55463af4d88]))) (.tip ([0x3d68e55483b18d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x39692153d3b18d88]))) (.fork
    (.tip ([0x3d68e55483b18d88])) (.tip ([0x4868e55463af4d88])))) (.fork (.fork (.tip
    ([0x4868e553d3b18d88])) (.tip ([0x3969215463af4d88]))) (.tip ([0x39692153d3b18d88])))) (.fork
    (.fork (.fork (.tip ([0x3d69215463ae4d88])) (.tip ([0x3d68e55463b20d88]))) (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x3969195483af4d88])))) (.fork (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x3d68e55483b18d88]))) (.tip ([0x4668e55483af4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x4868e553d3b18d88]))) (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x4868e55463af4d88])))) (.fork (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x3969195483af4d88]))) (.tip ([0x3969195483af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3969215463af4d88]))) (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x39692153d3b18d88])))) (.fork (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x3969215463af4d88]))) (.tip ([0x3968f55483b18d88]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip
    ([0x3969215463af4d88]))) (.fork (.tip ([0x3d68e55483b18d88])) (.tip ([0x3d68e55483b18d88]))))
    (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip ([0x3d69215393b18d88]))) (.tip
    ([0x3969215463af4d88])))) (.fork (.fork (.fork (.tip ([0x3d68e55463b20d88])) (.tip
    ([0x3d68e55483b18d88]))) (.fork (.tip ([0x3d68e55463b20d88])) (.tip ([0x3968f55483b18d88]))))
    (.fork (.fork (.tip ([0x4669215393af4d88])) (.tip ([0x3d69215463ae4d88]))) (.tip
    ([0x3d68e55483b18d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip
    ([0x3968f55483b18d88]))) (.fork (.tip ([0x3968f55483b18d88])) (.tip ([0x3968f55463b20d88]))))
    (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip ([0x39692153d3b18d88]))) (.tip
    ([0x3968f55483b18d88])))) (.fork (.fork (.fork (.tip ([0x4868e553d3b18d88])) (.tip
    ([0x4868e55463af4d88]))) (.fork (.tip ([0x4668e55483af4d88])) (.tip ([0x3968f55483b18d88]))))
    (.fork (.fork (.tip ([0x4668e55483af4d88])) (.tip ([0x3969215463af4d88]))) (.tip
    ([0x3968f55463b20d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3d68e55483b18d88]))
    (.tip ([0x4668e55483af4d88]))) (.fork (.tip ([0x4668e55483af4d88])) (.tip
    ([0x3969195483af4d88])))) (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip
    ([0x3d69215393b18d88]))) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x3d68e55463b20d88]))) (.fork (.tip ([0x39692153d3b18d88]))
    (.tip ([0x3969195483af4d88])))) (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip
    ([0x4868e553d3b18d88]))) (.tip ([0x3968f55483b18d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip ([0x4668e55483af4d88]))
    (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip
    ([0x39692153d3b18d88]))) (.tip ([0x4668e55483af4d88])))) (.fork (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip ([0x3d69195483ae4d88]))
    (.tip ([0x3d69215393b18d88])))) (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip
    ([0x4668e55483af4d88]))) (.tip ([0x3d69215393b18d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x39692153d3b18d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3d69215393b18d88])))) (.fork (.fork (.tip
    ([0x3d69195483ae4d88])) (.tip ([0x3968f55483b18d88]))) (.tip ([0x3d69215463ae4d88])))) (.fork
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3969195483af4d88]))) (.fork (.tip
    ([0x4868e55463af4d88])) (.tip ([0x4868e55463af4d88])))) (.fork (.fork (.tip
    ([0x4868e553d3b18d88])) (.tip ([0x3968f55463b20d88]))) (.tip ([0x3968f55483b18d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x3969195483af4d88]))) (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x3969215463af4d88])))) (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3d69195483ae4d88]))) (.tip ([0x3969195483af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3d68e55463b20d88])) (.tip ([0x3d69195483ae4d88]))) (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x4868e55463af4d88])))) (.fork (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x3d69215463ae4d88]))) (.tip ([0x3d69195483ae4d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip ([0x3d68e55463b20d88]))) (.fork
    (.tip ([0x3968f55463b20d88])) (.tip ([0x4668e55483af4d88])))) (.fork (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x3d68e55483b18d88]))) (.tip ([0x3d69215463ae4d88])))) (.fork
    (.fork (.fork (.tip ([0x3d69215393b18d88])) (.tip ([0x3969215463af4d88]))) (.fork (.tip
    ([0x4868e553d3b18d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3968f55483b18d88]))) (.tip ([0x3969215463af4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x3969195483af4d88]))) (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x3968f55483b18d88]))) (.tip ([0x3969195483af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3d69215393b18d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x3d69215463ae4d88])))) (.fork (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x3d69195483ae4d88]))))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3d69215393b18d88]))
    (.tip ([0x4668e55483af4d88]))) (.fork (.tip ([0x3d69215463ae4d88])) (.tip
    ([0x3d69215463ae4d88])))) (.fork (.fork (.tip ([0x39692153d3b18d88])) (.tip
    ([0x3968f55483b18d88]))) (.fork (.tip ([0x39692153d3b18d88])) (.tip ([0x3968f55483b18d88])))))
    (.fork (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x3d69195483ae4d88]))) (.tip ([0x3968f55483b18d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip ([0x3d68e55463b20d88]))) (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x4868e55463af4d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3969215463af4d88]))) (.tip ([0x3d68e55463b20d88])))) (.fork
    (.fork (.fork (.tip ([0x3d69215463ae4d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x4868e55463af4d88])) (.tip ([0x4668e55483af4d88])))) (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x4868e553d3b18d88]))) (.tip ([0x3d68e55483b18d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x4868e55463af4d88])) (.tip ([0x3d68e55483b18d88]))) (.fork
    (.tip ([0x4868e553d3b18d88])) (.tip ([0x3969195483af4d88])))) (.fork (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3d69215393b18d88]))) (.tip ([0x4868e55463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x39692153d3b18d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3d69195483ae4d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3968f55483b18d88]))) (.tip ([0x3968f55483b18d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4669215393af4d88])) (.tip ([0x4668e55483af4d88]))) (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x4868e55463af4d88]))) (.tip ([0x39692153d3b18d88])))) (.fork
    (.fork (.fork (.tip ([0x4868e553d3b18d88])) (.tip ([0x3968f55483b18d88]))) (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3d68e55463b20d88])))) (.fork (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x39692153d3b18d88]))) (.tip ([0x3969195483af4d88]))))))) (.fork
    (.fork (.fork (.fork (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip ([0x3969195483af4d88])))
    (.fork (.tip ([0x3968f55483b18d88])) (.tip ([0x3969195483af4d88])))) (.fork (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x39692153d3b18d88]))) (.tip ([0x4868e553d3b18d88])))) (.fork
    (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip ([0x4868e55463af4d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3969215463af4d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x4669215393af4d88]))) (.tip ([0x4868e553d3b18d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3d69195483ae4d88])) (.tip ([0x3d69195483ae4d88]))) (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x4868e553d3b18d88])) (.tip ([0x4868e55463af4d88]))) (.tip ([0x3d68e55483b18d88])))) (.fork
    (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip ([0x39692153d3b18d88]))) (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x3968f55483b18d88]))) (.tip ([0x3969195483af4d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x3969215463af4d88]))) (.fork
    (.tip ([0x3d68e55463b20d88])) (.tip ([0x3969215463af4d88])))) (.fork (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3d68e55463b20d88]))) (.tip ([0x39692153d3b18d88])))) (.fork
    (.fork (.fork (.tip ([0x3d68e55463b20d88])) (.tip ([0x3d69215463ae4d88]))) (.fork (.tip
    ([0x4868e55463af4d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x4868e553d3b18d88])) (.tip ([0x4668e55483af4d88]))) (.tip ([0x3d68e55463b20d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4868e553d3b18d88])) (.tip ([0x4868e553d3b18d88]))) (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3969195483af4d88])))) (.fork (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x3968f55483b18d88]))) (.tip ([0x3d68e55483b18d88])))) (.fork
    (.fork (.fork (.tip ([0x3d69215463ae4d88])) (.tip ([0x4868e55463af4d88]))) (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x3d69215393b18d88])))) (.fork (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x3968f55483b18d88]))) (.tip ([0x3968f55483b18d88]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x4668e55483af4d88])) (.tip
    ([0x3d69215463ae4d88]))) (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3d69195483ae4d88]))))
    (.fork (.fork (.tip ([0x4868e55463af4d88])) (.tip ([0x39692153d3b18d88]))) (.tip
    ([0x4668e55483af4d88])))) (.fork (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip
    ([0x3968f55483b18d88]))) (.fork (.tip ([0x3d68e55463b20d88])) (.tip ([0x39692153d3b18d88]))))
    (.fork (.fork (.tip ([0x4669215393af4d88])) (.tip ([0x3d68e55463b20d88]))) (.tip
    ([0x3968f55483b18d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x4868e553d3b18d88])) (.tip
    ([0x39692153d3b18d88]))) (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x4868e55463af4d88]))))
    (.fork (.fork (.tip ([0x4868e553d3b18d88])) (.tip ([0x3968f55483b18d88]))) (.tip
    ([0x3968f55483b18d88])))) (.fork (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip
    ([0x3969195483af4d88]))) (.fork (.tip ([0x3969195483af4d88])) (.tip ([0x3968f55483b18d88]))))
    (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip ([0x3969215463af4d88]))) (.tip
    ([0x3d68e55483b18d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3968f55483b18d88]))
    (.tip ([0x39692153d3b18d88]))) (.fork (.tip ([0x3d69195483ae4d88])) (.tip
    ([0x39692153d3b18d88])))) (.fork (.fork (.tip ([0x3d69215393b18d88])) (.tip
    ([0x3d68e55483b18d88]))) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x3d68e55463b20d88]))) (.fork (.tip ([0x3d68e55483b18d88]))
    (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip ([0x3d69195483ae4d88])) (.tip
    ([0x3969195483af4d88]))) (.tip ([0x3d69215463ae4d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x3969215463af4d88]))) (.fork (.tip ([0x3968f55463b20d88]))
    (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip
    ([0x39692153d3b18d88]))) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3968f55483b18d88]))) (.fork (.tip ([0x3969215463af4d88]))
    (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip
    ([0x39692153d3b18d88]))) (.tip ([0x3d69215393b18d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x4669215393af4d88])) (.tip ([0x4868e55463af4d88]))) (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x4669215393af4d88])))) (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3968f55463b20d88]))) (.tip ([0x4868e55463af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3d69215463ae4d88])) (.tip ([0x3d69215393b18d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x4868e55463af4d88])))) (.fork (.fork (.tip
    ([0x3d69195483ae4d88])) (.tip ([0x3969215463af4d88]))) (.tip ([0x4668e55483af4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip ([0x3968f55483b18d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3d69215463ae4d88]))) (.tip ([0x3969195483af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip ([0x4668e55483af4d88]))) (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3d68e55463b20d88])))) (.fork (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3d69215393b18d88]))) (.tip ([0x3969215463af4d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x3d69215393b18d88])) (.tip ([0x3d68e55463b20d88]))) (.fork
    (.tip ([0x3969195483af4d88])) (.tip ([0x3969215463af4d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3969195483af4d88]))) (.tip ([0x3d69215463ae4d88])))) (.fork
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3d68e55463b20d88]))) (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip
    ([0x4868e55463af4d88])) (.tip ([0x39692153d3b18d88]))) (.tip ([0x3d69215463ae4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip ([0x3969215463af4d88]))) (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x4668e55483af4d88])))) (.fork (.fork (.tip
    ([0x4868e55463af4d88])) (.tip ([0x3969215463af4d88]))) (.tip ([0x3969195483af4d88])))) (.fork
    (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3969195483af4d88])))) (.fork (.fork (.tip
    ([0x4669215393af4d88])) (.tip ([0x3969195483af4d88]))) (.tip ([0x3969215463af4d88])))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip
    ([0x39692153d3b18d88]))) (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3968f55463b20d88]))))
    (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip ([0x3d68e55483b18d88]))) (.tip
    ([0x3968f55483b18d88])))) (.fork (.fork (.fork (.tip ([0x3d69215463ae4d88])) (.tip
    ([0x3969215463af4d88]))) (.fork (.tip ([0x4868e55463af4d88])) (.tip ([0x4668e55483af4d88]))))
    (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip ([0x4668e55483af4d88]))) (.tip
    ([0x3d68e55463b20d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x4868e55463af4d88])) (.tip
    ([0x3d68e55483b18d88]))) (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3d68e55463b20d88]))))
    (.fork (.fork (.tip ([0x39692153d3b18d88])) (.tip ([0x3968f55483b18d88]))) (.tip
    ([0x39692153d3b18d88])))) (.fork (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip
    ([0x4868e55463af4d88]))) (.fork (.tip ([0x39692153d3b18d88])) (.tip ([0x3d69215393b18d88]))))
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3d69215393b18d88]))) (.tip
    ([0x3969195483af4d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3d69215393b18d88]))
    (.tip ([0x3969195483af4d88]))) (.fork (.tip ([0x39692153d3b18d88])) (.tip
    ([0x3d68e55483b18d88])))) (.fork (.fork (.tip ([0x3d68e55463b20d88])) (.tip
    ([0x3d68e55483b18d88]))) (.tip ([0x3d69195483ae4d88])))) (.fork (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3969215463af4d88]))) (.fork (.tip ([0x4868e55463af4d88]))
    (.tip ([0x3969215463af4d88])))) (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip
    ([0x4868e55463af4d88]))) (.tip ([0x3d68e55483b18d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x4868e55463af4d88]))) (.fork (.tip ([0x4868e55463af4d88]))
    (.tip ([0x4868e55463af4d88])))) (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip
    ([0x39692153d3b18d88]))) (.tip ([0x4868e55463af4d88])))) (.fork (.fork (.fork (.tip
    ([0x3d68e55463b20d88])) (.tip ([0x3969215463af4d88]))) (.fork (.tip ([0x4668e55483af4d88]))
    (.tip ([0x3d69195483ae4d88])))) (.fork (.fork (.tip ([0x3d69215393b18d88])) (.tip
    ([0x3d68e55483b18d88]))) (.tip ([0x4868e553d3b18d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x3968f55483b18d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x3968f55483b18d88]))) (.tip ([0x3d68e55483b18d88])))) (.fork
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x4868e55463af4d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x4668e55483af4d88])))) (.fork (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3d68e55483b18d88]))) (.tip ([0x4868e553d3b18d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x4668e55483af4d88])) (.tip ([0x4868e553d3b18d88]))) (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3969195483af4d88])))) (.fork (.fork (.tip
    ([0x4868e55463af4d88])) (.tip ([0x3d68e55483b18d88]))) (.tip ([0x39692153d3b18d88])))) (.fork
    (.fork (.fork (.tip ([0x4868e553d3b18d88])) (.tip ([0x3968f55483b18d88]))) (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x39692153d3b18d88]))) (.tip ([0x3d68e55463b20d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x4668e55483af4d88])) (.tip ([0x3968f55483b18d88]))) (.fork
    (.tip ([0x3d68e55483b18d88])) (.tip ([0x4868e55463af4d88])))) (.fork (.fork (.tip
    ([0x4868e553d3b18d88])) (.tip ([0x3d68e55483b18d88]))) (.tip ([0x3d69215463ae4d88])))) (.fork
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x4668e55483af4d88])))) (.fork (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x3969195483af4d88]))) (.tip ([0x3969215463af4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip
    ([0x3d69215463ae4d88])) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3969195483af4d88]))) (.tip ([0x3d69195483ae4d88])))) (.fork
    (.fork (.fork (.tip ([0x3d69195483ae4d88])) (.tip ([0x4669215393af4d88]))) (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x3d69215463ae4d88])))) (.fork (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x4669215393af4d88]))) (.tip ([0x3d68e55483b18d88]))))))))
    (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip ([0x3d68e55483b18d88])) (.tip
    ([0x3969215463af4d88]))) (.fork (.tip ([0x3968f55483b18d88])) (.tip ([0x3968f55463b20d88]))))
    (.fork (.fork (.tip ([0x4868e553d3b18d88])) (.tip ([0x3968f55483b18d88]))) (.tip
    ([0x3969195483af4d88])))) (.fork (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip
    ([0x3969215463af4d88]))) (.fork (.tip ([0x3968f55483b18d88])) (.tip ([0x3d68e55483b18d88]))))
    (.fork (.fork (.tip ([0x39692153d3b18d88])) (.tip ([0x4868e553d3b18d88]))) (.tip
    ([0x3968f55483b18d88]))))) (.fork (.fork (.fork (.fork (.tip ([0x4668e55483af4d88])) (.tip
    ([0x39692153d3b18d88]))) (.fork (.tip ([0x3d68e55483b18d88])) (.tip ([0x4868e55463af4d88]))))
    (.fork (.fork (.tip ([0x3969195483af4d88])) (.tip ([0x4668e55483af4d88]))) (.tip
    ([0x3968f55483b18d88])))) (.fork (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip
    ([0x39692153d3b18d88]))) (.fork (.tip ([0x3968f55483b18d88])) (.tip ([0x3969215463af4d88]))))
    (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip ([0x4668e55483af4d88]))) (.tip
    ([0x3d69215463ae4d88])))))) (.fork (.fork (.fork (.fork (.fork (.tip ([0x3969215463af4d88]))
    (.tip ([0x4668e55483af4d88]))) (.fork (.tip ([0x4668e55483af4d88])) (.tip
    ([0x4868e55463af4d88])))) (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip
    ([0x3d69215463ae4d88]))) (.tip ([0x3d69215393b18d88])))) (.fork (.fork (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x3968f55463b20d88]))) (.fork (.tip ([0x3d68e55463b20d88]))
    (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip
    ([0x3969195483af4d88]))) (.tip ([0x3968f55483b18d88]))))) (.fork (.fork (.fork (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x3d68e55483b18d88]))) (.fork (.tip ([0x3968f55483b18d88]))
    (.tip ([0x3968f55483b18d88])))) (.fork (.fork (.tip ([0x3d69215463ae4d88])) (.tip
    ([0x3969195483af4d88]))) (.tip ([0x4868e553d3b18d88])))) (.fork (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x39692153d3b18d88]))) (.fork (.tip ([0x3969195483af4d88]))
    (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip ([0x3968f55483b18d88])) (.tip
    ([0x3969195483af4d88]))) (.tip ([0x3d68e55483b18d88]))))))) (.fork (.fork (.fork (.fork (.fork
    (.fork (.tip ([0x3d68e55483b18d88])) (.tip ([0x3968f55483b18d88]))) (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x3969215463af4d88])))) (.fork (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x3969215463af4d88]))) (.tip ([0x3d68e55463b20d88])))) (.fork
    (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3969215463af4d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x3d69215393b18d88])) (.tip ([0x4868e55463af4d88]))) (.tip ([0x3969195483af4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3969215463af4d88])) (.tip ([0x3d68e55463b20d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x3969215463af4d88])))) (.fork (.fork (.tip
    ([0x3968f55483b18d88])) (.tip ([0x4669215393af4d88]))) (.tip ([0x39692153d3b18d88])))) (.fork
    (.fork (.fork (.tip ([0x3d69195483ae4d88])) (.tip ([0x4668e55483af4d88]))) (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x3d68e55483b18d88])))) (.fork (.fork (.tip
    ([0x4868e553d3b18d88])) (.tip ([0x4668e55483af4d88]))) (.tip ([0x3d69195483ae4d88])))))) (.fork
    (.fork (.fork (.fork (.fork (.tip ([0x39692153d3b18d88])) (.tip ([0x4868e55463af4d88]))) (.fork
    (.tip ([0x3d69215393b18d88])) (.tip ([0x4668e55483af4d88])))) (.fork (.fork (.tip
    ([0x3969195483af4d88])) (.tip ([0x3969215463af4d88]))) (.tip ([0x3d68e55463b20d88])))) (.fork
    (.fork (.fork (.tip ([0x3d69215393b18d88])) (.tip ([0x3969215463af4d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x4668e55483af4d88])))) (.fork (.fork (.tip
    ([0x3968f55463b20d88])) (.tip ([0x3969215463af4d88]))) (.tip ([0x4668e55483af4d88]))))) (.fork
    (.fork (.fork (.fork (.tip ([0x3968f55463b20d88])) (.tip ([0x3969215463af4d88]))) (.fork (.tip
    ([0x3d68e55483b18d88])) (.tip ([0x39692153d3b18d88])))) (.fork (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x4668e55483af4d88]))) (.tip ([0x4868e553d3b18d88])))) (.fork
    (.fork (.fork (.tip ([0x4868e553d3b18d88])) (.tip ([0x39692153d3b18d88]))) (.fork (.tip
    ([0x39692153d3b18d88])) (.tip ([0x3969215463af4d88])))) (.fork (.fork (.tip
    ([0x3969215463af4d88])) (.tip ([0x4668e55483af4d88]))) (.tip ([0x3d68e55483b18d88]))))))))))) i)

/-- The stage with 28 crossings scanned. -/
noncomputable def stage28 : Stage :=
  readStage 28 434 2 [46, 54, 55, 40, 53, 49, 50, 51, 21, 48, 44, 47, 14, 45,
  36, 43, 38, 41, 34, 39, 32, 37, 0, 35, 30, 33, 9, 31, 24, 28, 23, 26, 17, 25, 20, 22, 19, 3, 18,
  5, 16, 12, 15, 10, 13, 6, 11, 4, 8, 1, 2, 7] [(1, 7), (2, 6), (7, 5), (4, 8), (8, 0), (6, 10),
  (11, 3), (10, 12), (13, 5), (12, 14), (15, 3), (5, 17), (16, 14), (3, 19), (18, 14), (19, 21),
  (20, 22), (22, 14), (17, 25), (25, 23), (23, 27), (26, 14), (24, 28), (28, 0), (9, 31), (31, 29),
  (30, 32), (33, 29), (0, 34), (35, 29), (32, 36), (37, 29), (34, 38), (39, 27), (38, 40), (41, 29),
  (36, 42), (43, 29), (14, 44), (45, 27), (44, 46), (47, 21), (21, 48), (49, 50), (51, 46), (40,
  52), (53, 27), (46, 54), (55, 27)] (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [] 0 125
  [0x1080b436080811c6c0c2020000501080b43a08080040210154741010004004])) (.tip (readGen
  [0xa8e82] 16 146
  [0x360c083620210154741010371a017ca80c2040008b00f80b43a6c181015c04202a8e82686c10200bc005,
  0x8404eb4]))) (.fork (.tip (readGen [0x3454a8e84] 15 145
  [0x3a09a1b04080d001080aa3a080819e0210168a8101020803e02a8e9b060405600f809d546c18100b8006,
  0x1501846c0be04000fe00f80aa])) (.tip (readGen [0x7552a68d0d86] 10 138
  [0x3a08080c801f0168a811d36081009001e016874101011004202d151d060401701080b43a6c1810048010,
  0x3608082cc01f013a6c10104d804202d150202060008405a1d04a8d820405f008804e9b04040b501080b4,
  0x68741810625501846c0be040018200f80b45408082fc02101687410105d804202d151d0604174010809d,
  0x7c05a2a04041a200f80aa])))) (.fork (.fork (.tip (readGen [0xd0e9d54a8d86] 8 136
  [0xf4021013a6c101058003e02d15020209e808405a2a040411500f809d3608081c001f0168a8101013c007,
  0x7c04e9b040419e00f009d3608082])) (.tip (readGen [0x343aa8d84] 12 141
  [0x10809d36080833201f813a6c10106595017c740c2040015501040b454080828602081546c101031c005]))) (.tip
  (readGen [0x1d68d0d84] 11 139
  [0x5474d8302025808204e9b040404a01040b45474181011403e027551b060402101080b454741810078019,
  0x360c08134020813aa8d8302038807e0551d360c080d001f8168a8e8302032808405a1d360c080c602101,
  0x6040c400fc09d36080816401f813ad0d8302056808404eb4360c0813c740bf3605f820004d808404eb4,
  0x604140010409d3608082700208168a8101045c04102a8e9b06040e1010409d546c181034804202a8e9b,
  0x4001a401040b454080830a0208168a8101061004202d151d060417700f809d546c1810550042027551b,
  0x150182740c1])))) (.fork (.fork (.fork (.tip (readGen [0x343aa8d84] 11 139
  [0x8205534360c0809201f8168a811d36081008ad00be3a0611b0310180008403e02d15023a6c1020078011,
  0x360c0813801f0154d0d830204d340304e817e08000e2d00bf5405f8200037807c05a1d04a8d820403180,
  0x40414900f80b454080828201f813aa8d8302070b402fd5017e08001a401f013aa8d830206200840551d,
  0x8405a2a0474d82040d2808405a2a0474d82040cf808205a2a0474d82040bd808205a2a])) (.tip (readGen
  [0xd0e9d54a8d86] 7 134
  [0x206f008405a2a0474d8204054807c05a2a040404e540631d0310d81840c000800220168a810100fc00f,
  0x208f808804eb4360c0823c0210168a8101045003a02a9a1b0604112010809d3608081be024013aa8d83,
  0x36080830c01f0154d0d83020b1008804e9b040415f010809d3608082b801f0168a810104ec03e0274d82,
  0xf009d]))) (.fork (.tip (readGen [0x343a74d84] 15 145
  [0x10809d36080825e01f0154741343608101fc01f01686c101032c003])) (.tip (readGen
  [0x7552a68d0d86] 13 142
  [0x360c081e00210154d0e830203f007c04eb4360c080ee01e0168a811d3608100ec01f013a6c101014800c,
  0x540611d02f0d81781000324021013ad0d83020a6808804eb4360c0828e01f013ad0d83020a2008405a1d,
  0x7c05a2a3a0c0835201f0154d0e83020ce8084055343a0c0832ed00c2])))) (.fork (.fork (.tip (readGen
  [0xd0d82] 10 138
  [0x360c0816201f0154741010191a017c6c0be040005c6805f1b02f8100005c03e02a8e82686c102004800a,
  0x547410105d803e02a8e82020b9807c04e9b040413700f809d686c181030403e02d0e8202060007c04eb4, 0x1f01]))
  (.tip (readGen [0x2a3ad0d84] 9 137
  [0x274d820209a808404e9b040413301080b45408e9b040812600f80b45408081d801f01546c10102f400a,
  0x2d1502020c4008405a1d0404181010809d3608082c601f0168a8101055804202d15023a6c10204f803e, 0x42])))
  (.tip (readGen [0x2a3ad0d84] 9 137
  [0x3e0274d8202099807c0551d040412801080b45408081d801f01686c10103a8004]))))) (.fork (.fork (.fork
  (.fork (.tip (readGen [0xd0e82] 4 130
  [0x2085007805a2a0474d820402eb402f0e8188080009801f01546c10100e803c02a8e82686c102002c005,
  0x3e02a8d82])) (.tip (readGen [0xd0e82] 7 134
  [0x2401f01686c101044404202a8e820205c008405a2a040406100f809d3608080bc021016874101004c008,
  0x8405a1d360c082dc01f01546c1010450e817804002]))) (.fork (.tip (readGen [0xa8e9d68d0d86] 3
  128 [0x210168a8101046003e027551b06041083605f0100082007c04e9b040409400f80b4547418100d8005]))
  (.tip (readGen [0xd0d82] 13 142
  [0x3a0c081aa01e013ad0d8302064009005a2a3a0c080fc01e013ad0d830203b008804eb4546c201009c009,
  0xd00bc3605e02000d48090055343a0c0832401e0154741343608101e0022013ad0d830206b809005a2a])))) (.fork
  (.fork (.tip (readGen [0x343aa8d84] 11 139
  [0xfc0b45408e9b040806501040b43a0951b0408063010809d546c181012c03f02d15023a6c102011400f,
  0x7e0551b04040b200fc0aa686c18102b404202a9a1b060409a3a0609b030410001bc03f027551b0604068,
  0x67c04102d15023a6c10205eda017c740c43606103000a0008404eaa360c0818801f8168a8d830205b80,
  0x4202d15023a6c102069404102d15023a6c102])) (.tip (readGen [0xd0e9d54a8d86] 10 138
  [0x10809d3608080c80210168a8101014004202a8d8202023807c04e9b040404200f80aa3a6c181005c00e,
  0x1080aa686c181030403e027551b06040be00f80b436080816a0210154d0d8302058807c0551b0404099,
  0x220168a811d360810312021013a6c10105cc03e02d0d82020b300840551b0404137]))) (.tip (readGen
  [0x343a74d84] 16 147 [0x8405a1b04040d101080aa3608080ae01f013a6c10100bc003])))) (.fork (.fork
  (.fork (.tip (readGen [0x1d68d0d84] 15 145 [0xf80b43a080806401f013a6c10100c4002])) (.tip
  (readGen [0x2a3ad0d84] 16 147
  [0x3c02d0e82020d8808405a1b040408b011009d3608080ae01f01547410100bc004]))) (.fork (.tip
  (readGen [0xd0e82] 10 138
  [0x6040b66805e2a02f0d81880c0016202101686c10102b1a0184740be040004800e80b454741810048010,
  0x6c0210168a8d8302093b402f8d817c080018201f01547413436081017c01f01547410102e804202d151b,
  0x8805a2a0474d82040c1008404e9b040417e01080b43a6c18105d004202d151b060415100f80b45408082,
  0x840551d360c0831c021015474d83020c480])) (.tip (readGen [0x7552a68d0d86] 16 146
  [0x340308e817c0800362021013a6c1010168002])))) (.fork (.fork (.tip (readGen [0xd0e82] 13 142
  [0xf80b4547418103c1a0184740c204000d76805f2a02f8e817c6c0be08000c8540611b02f810001d8009,
  0x6041a900f80aa3a6c181065c04202d15023a6c102064803e02d151b060414401080aa3a09a1b04080fa,
  0x3e02d0e9b])) (.tip (readGen [0x2a3ad0d84] 5 131
  [0x60416900f80aa68741810565501846c0be040011a00f80b45408e9b040810b00f809d686c18100e0006,
  0x1a017ca80c23a0611b030820005e0044027551b]))) (.tip (readGen [0xa8e82] 14 144
  [0xf00aa686c18103dc03e02d15020207a807c05a1b040407b00fc0b43608080f401f81687410101b4009,
  0xfc0b436080833601f816874101052004202d150202081008405a2a04040fb])))))) (.fork (.fork (.fork (.fork
  (.fork (.tip (readGen [0xd0e82] 2 128
  [0x4202d0d8202083807c04e9b040400e01080aa3a08080120210168a8101001c004])) (.tip (readGen
  [0xd0e82] 4 130
  [0x3a6c1020175a01846c0c2040004c01080aa3608080740210168a810100dc04402a8e82686c102002c008,
  0x7c05a1b0404168010809d3608082ae01f015474101041403e02d1502]))) (.fork (.tip (readGen
  [0xa8e9d68d0d86] 15 146 [0x4202d150202098007c05a2a040408a00f80aa36080811201f01547410100b8004]))
  (.tip (readGen [0xa8e9d68d0d86] 10 138
  [0x68a811d3608102a20210168a810104ac04202a8d820205d008405a2a040404401100b4546c181004800a,
  0xc73402f15017c6c0c2060018900f00b45474181060803e02a8e82020bf007c055343a0c082e801f01,
  0xd00be5405f02])))) (.fork (.fork (.tip (readGen [0xd0e82] 11 140
  [0x20813a6c10106900410274d820204d807e05a2a040406b00fc0aa3a08080d001f81686c1010124005])) (.tip
  (readGen [0x2a68d0e84] 15 145
  [0x4040db00f00b4546c181034003c02a9a1b060405600f80b45408e9b040802e3a0611b030810000a4009,
  0xf00b43a6c18106b803e02d0e9b060413001200aa687418103f804402d0e820207b007805a2a]))) (.tip
  (readGen [0xd0e82] 14 144
  [0x54741343608101f8022015474d830207b80840551d04040f501080b43608081400208168a810101b4007,
  0x7c04e9b04041aa010409d36080825a02101])))) (.fork (.fork (.fork (.tip (readGen
  [0xd0e9d54a8d86] 15 146 [0x3e0274d8202098008404e9b040408a00f80aa36080805a01f01686c10100a4004]))
  (.tip (readGen [0xd0d82] 10 138
  [0x7c055343a0c0830401f01687410105f804202a8e8202095807c04eb4360c0816202101686c1010058006,
  0x1f0168a8e83020c480]))) (.fork (.tip (readGen [0xa8e9d68d0d86] 7 134
  [0x8805534360c081bcd00c2540621d0308d81881000152021013a6c101013803e02d15023a6c102010000d,
  0x1080b454080823e0220168a8d830208f007c04e9b040411400f809d546c181044804202d15020206f80,
  0x8404eaa360c082c401e0168a8101057c03e02d1502020ae007c04e9b040413b])) (.tip (readGen
  [0x1d68d0d84] 14 143
  [0x6040a001100aa3a6c181020003e02d15023a6c10201e0044027551b06040583a05e1b02f010000c000f,
  0xf6740ba3605d02547410103dc0440274d820206c807804eb4360c0819c01e013a6c101032803c0275a1b,
  0x78740c404001aa010809d546c1810538e817c6c0be040012d00f80aa3ad0d840207e00840551d360c081,
  0x220168a810106ad501])))) (.fork (.fork (.tip (readGen [0x3454a8e84] 12 141
  [0x780551d360c081a801f015474101031c03c02a8e9b060407501100b43608080d20210154741010088007,
  0xf00b45408081de01c0168a8d830207300])) (.tip (readGen [0x343a74d84] 5 131
  [0x2101546c10105a9a017c6c0c2040016900f809d3608082b001f01686c10100ec004]))) (.tip (readGen
  [0x3454a8e84] 9 137 [0x7c0551b04040ec01080b45408081d40210154741010134003]))))) (.fork (.fork
  (.fork (.fork (.tip (readGen [] 10 137
  [0x26404202d0e820204c007c0551d04d0d8204032340308d8184080002cd00be3605f0254741010048008,
  0xf80b43a6c18104dce817c6c0be04d0e82020609d02f8d817c09a1d04040b101080b43a6c181])) (.tip
  (readGen [0x2a3ad0d84] 4 129
  [0x7c740be3605f04000519d02f8d817c09a1d040405d01080b45408e9b040803a010809d686c18100dc008,
  0x15018804002e001e013aa8d83020b40084055343a0c082aea80c23605f020008cb40309501]))) (.fork (.tip
  (readGen [0xd0e82] 11 138
  [0x826c0c106d0d8202024807c05a2a3a6c2010115a017c6c0be04a8d8202010807c05a2a3a6c201007801b,
  0x4d0d82040339d02f8d817c09a1d04040636805f1b02f812a3a0808096740bf3605f82000252a0308e81,
  0x40409a680609b030412a3608080e2d00bf3605f82546c10101bda01826c0c104a8e8202034007c0551d,
  0x5405f9d02fc13436080815a6c0bc02d0d820204f340311501846c0be0674d820204e2a02f8d817c09a1b,
  0x2a8e82686c1020389a017e6c0bf04a8e8202070b402fcd817e0951b04040d201040aa3a09a1b04080c3,
  0x40c2807e05a2a0474d82040c2008405a2a3a6c20105dc03e02d151b06041416805f9b02fc10004e0041,
  0x8405a2a3a6c201069404202d151d36100833e020815474d83020cc007e05a2a0474d82])) (.tip (readGen
  [0xa8e9d68d0d86] 12 140
  [0x60407201080b45408e9b040805300f00b45474181008c044027551b060402201080b4546c181007c00c,
  0x2f0100065003e02a9a1d06041906805e2a02f0e81786c0c408000f100f009d546c181034c03c027551b,
  0x4202a9a1d06041a7540621d02f01000665a017ca80be04001965405e1d])))) (.fork (.fork (.tip
  (readGen [0x343aa8d84] 15 145
  [0x7c0551b04040cf00f80b45408080b2a80c236061020002b007c0551b040403101080aa3a6c18100b8006,
  0x210154d0d830206800])) (.tip (readGen [0xd0d82] 6 132
  [0x60416100f80aa3a08082b6d00c23a0621b0308180056803e0275a1b060411001080aa3a6c1810374006,
  0x6805f1b02f810005b00420275a1b]))) (.tip (readGen [0x343a74d84] 15 145
  [0x4c00420274d820209780840551d040410300f80b43608081b6740c23606102000681b02f008000b4006,
  0xf80aa3a6c181])))) (.fork (.fork (.fork (.tip (readGen [0x2a68d0e84] 6 133
  [0x1f01686c10105ac03e02d0d8202091807c05a1b040412000f80b43a080821c0210168a810100f0005])) (.tip
  (readGen [0xd0e82] 12 140
  [0xd401f0168a8d8302029808805a2a0474d8204011b402f1501786c0b8060002200f80b45474181007c018,
  0x3a6c18101f1a01786c0bc04a8d820203a9d0310d818808000e4d00c43605e0200038008405a2a360c080,
  0x310100034da0178a80bc04000c96805f2a02f8e817c6c0be08000c601100aa3a09a1b04080c501080aa,
  0x9401f0168a8d83020a1807c05a2a360c082840220168a8e8302077340310d81880951b04040d4680621d,
  0x68a811d36081034001f015474d83020cb00840551d360c08328021016874d83020c8007805a2a360c082,
  0x7c05a1d360c0834e01e0168a811d36081034c01e01]))) (.tip (readGen [0x3454a8e84] 8 135
  [0x2a8e820205700840551d040409701100aa6874181018804202d151d060403d00f80aa6874181005000f,
  0x2a8e9b060411500f80b45408081d20210168a8d8302070008405a1b04040bb3a0611b02f810002e403e,
  0x2a8d82020c5807c0551b040417101080aa3a6c181059004202d151b060416001080b45474181049403e, 0x42])))
  (.fork (.fork (.tip (readGen [0x2a68d0e84] 15 145
  [0x4040f600f80b4546c181034003e02a9a1b060405600f80b45408e9b040802e5405f1d030810000a4008,
  0x3e02d0e9b06041ae01080b43a08082000220154d0e830207f008405a1d])) (.tip (readGen [0x2a3ad0d84]
  6 133 [0x4202d1502020bc808404e9b040416b00f80aa3a08082b401f01686c1010438004]))) (.tip
  (readGen [0xd152a3a74d86] 13 142
  [0x3a080819801e0168a8d8302042008805a2a360c080fc022015474d830203b808805a2a3a6c201009c014,
  0x3608081f201e0154d0d8302078007c0551b04040e5540611b0308100039004802d151b06040d500f00aa,
  0x51c04402a8e9b060414401100b43a0951b04081313a05e1b031010003f5501786c0bc04000fa00f00b4,
  0x2d151b060419d00f00b4546c181065c04202d0e82546c102064803c02a8e9b060414d00f80aa3a6c181,
  0x11009d546c18106a4042]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0x3454a8e84] 2 127 [0x1080b436080814201f015474101024803e02a8d82020481b03080800024004])) (.tip
  (readGen [0xa8e9d68d0d86] 4 130
  [0x8805a2a0404170010809d3608082140220168a8e830202e807804eaa360c08098021013a6c10100e8005, 0x0])))
  (.fork (.tip (readGen [0xa8e9d68d0d86] 14 144
  [0x8405a2a040408601080aa36080810a02101547410100c0003])) (.tip (readGen [0x7552a68d0d86] 12
  140 [0x408070011009d686c181014ce81786c0bc040002301100b45408e9b040802201100b43a6c181007c016,
  0x3a6c18103b804402d15023a6c102032403e0275a1b060407300e00b45408e9b040807201100b45408e9b,
  0x804155010809d686c181052c0440275a1b060414a010809d686c181050803c02a9a1d06040f101100b4,
  0x3a0c0833201e0154d0e83020ca34030950184740bc3605e04000c8807c05a2a3a0c0832001e013aa9a1b,
  0x8405a2a3a0c0834e740bc3605e02000d32a0310d8178080034001f0154d0e83020ce007805534])))) (.fork (.fork
  (.tip (readGen [0x2a3ad0d84] 11 139
  [0x6040686805f9b0304100019403f02a8e82686c102018c041027551b06040496805faa02fc100011400e,
  0x1a01f81546c101038804102a9a1d060409b00f809d546c181026804102d15023a6c10201bc03f02a9a1b,
  0x4001a568060aa0308e81820c0033ed00c15406082000bd808805a2a0474d82040a02a0304d818208002,
  0x1a0184a80c2])) (.tip (readGen [0xd0e9d54a8d86] 14 144
  [0x7e04e9b040419b00f80aa36080814001f81686c10101b4003]))) (.tip (readGen [0x3454a8e84] 12 141
  [0x2101686c101031403e02a8e9b060407501080aa3a080804401f0168a8101007c004])))) (.fork (.fork
  (.fork (.tip (readGen [0x343aa8d84] 13 143
  [0x21013a6c101021003e02a8d82020151d02f8d8184080004e01f0168a81010094004])) (.tip (readGen
  [0x2a68d0e84] 8 135
  [0x2d0e9b06040e001080b454080815c02101687410102a803c02d151d060406201100aa686c181013c00f,
  0x2d0d820209d007c05a1b040413400f80b4546c18104c8e817c6c0be040012500f80aa687418103a0042,
  0x3608082fe0210168a811d3608102de01f016874d83020b0008405a2a040414501080aa686c18104f003e,
  0xf809d]))) (.fork (.tip (readGen [0x3454a8e84] 10 137
  [0x404c807c0551d040409801080aa3a6c18101b804202d0eaa3610080b8740be3605f025474101012000c,
  0x604116680611d0308d81880d51d04040c100f809d546c181030004202d0d8202053007c0551d04d0d82,
  0x1d02f8d817c0951b04041a301080aa3a6c181059c04202a8e82686c10204dc03e02d151b])) (.tip (readGen
  [0x1d68d0d84] 12 141
  [0x1e0168a8101069803e02d0e82020c8007804eaa360c082aa022013a6c10101c0004])))) (.fork (.fork (.tip
  (readGen [0x2a3ad0d84] 11 139
  [0x3608102a801f013a6c101050404202a9a1d060409c680609b0304100019403f02a8e82686c102018c008,
  0x4102d1502020cc007e05a1d040418500fc0b43a080830801f0168a811d])) (.tip (readGen [0x343aa8d84]
  9 137 [0x308100049803e02a8d8202058007c0551b040404601080aa3a6c181006c03e02d0e82546c1020054008,
  0x1f013a6c101068403e02d1502020b2807c04e9b04041565405f1d]))) (.tip (readGen [0xd152a3a74d86]
  14 144 [0x7405a2a360c081ee01e01686c10103d404402a8e8202050007c0551b040407b01080aa3a6c18100a0008,
  0x7c0551b04041ad6805f1d030810003f004202d0d820207d80]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [] 9 137
  [0xf80aa3a08081d402101687410102c004202a8e82686c102010da0184a80c23a0611b02f82000054006,
  0x3e02d0d82020be00840551d040410f])) (.tip (readGen [0x343aa8d84] 8 135
  [0x546c18102e404202d150202059807c0551b04040ae01080b43a0951b040806201080b4546c18100f400b,
  0xb2008405a2a040415200f80b45408e9b040812901080aa3a6c18104755017c740c2040011500f809d,
  0x10809d360808316a80c23a06102]))) (.fork (.tip (readGen [0x343aa8d84] 4 129
  [0x308d81840951b040404c680611d02f8d817c0c000740210168a8d830201b807c04eaa686c201002c00c,
  0x474d820408c9b02f80800428042027551b060410500f80b45408e9b04080a300f00b45474d840202e9d,
  0x7805a2a0474d82040b8007c05534360c082d001f015474d83020ab807c05a2a])) (.tip (readGen
  [0xa8e9d68d0d86] 13 142
  [0x3f00840551b040407d00f80b45408080f20220168a811d3608100eed00c454062023a6c101009c018,
  0x360c081c8d00c8540661b03101800355a017ca80be0400084540611b030810001fda0188a80c83606203,
  0x686c18103e803c02a8d820207c808405a2a04040f300f00b4546c18103c003e02d150202072808405534,
  0x40a3808805a2a0474d82040a2008405a2a3a0c0826202101547410104b004602a9a1b06040fd00e00aa,
  0x5406102000ceb402f150178080032e0210168a8e83020c9007805a2a0474d82040a6807c05a2a0474d82,
  0x88055343a0c08352d00c2])))) (.fork (.fork (.tip (readGen [0x2a68d0e84] 14 143
  [0x2d15023a6c10200c0e817c6c0be04d1502020161d02f8d817c09a1b04040283a0621b03101000098012,
  0x546c181028003802a9a1d060408001080b43a6c18101eda017ca80be040007800f00aa686c1810160044,
  0x3a0c081f601f0154d0e9b08040f701100b43a08081e80220168a8101036404402d151b06040ce00f00b4,
  0x3c02d0e9b060419501080aa686c1810539a0184740c2040014800e80b43aa8d840207e008405534])) (.tip
  (readGen [0x343aa8d84] 12 141
  [0x1f813a6c1010659a0184a80be040015500fc0b454080828401f81546c1010318004]))) (.tip (readGen
  [0x343aa8d84] 13 143
  [0x1f0168a8101053404202a8d820206b807c04e9b04040d56805f1b02f8100009c004])))) (.fork (.fork (.fork
  (.tip (readGen [0xd0e82] 17 148 [0x2101687410100d4001])) (.tip (readGen
  [0xd0e9d54a8d86] 9 136
  [0x686c18102bc03e02a8d820204e807c04e9b040404100f00aa6874d840200d80840551d686c201005401e,
  0x7e022013aa8d830205e808404eaa360c08178a80be3a05e1b02e818002d004202a9a1b06040b000f80aa,
  0x3a05f1b02f810004cc0420274d820209500840551d360c0825001f013ad0d830208780880551d360c081,
  0xa81d0310d8188080029e02101686c1010518e817c6c0be04d15020209f340308e81886c0c20600135,
  0x840551d360c082f8740be3605f02000b29d02f8d817c08002c60220168a811d3608102ac740be3605f02,
  0x40c6008405a2a0474d82040c5007c05a2a0474d82040c4007c05a1d360c08302021016874d83020c000,
  0x8405a2a0474d82040d0808405a2a0474d82040c6807c05a2a0474d82]))) (.tip (readGen
  [0xd0e9d54a8d86] 10 138
  [0x68a810101b80420274d8202022008404e9b040404201080b45408e9b040801d011009d686c1810048014,
  0x6040c1010809d546c18102f950184740c236062030005b008405a1b04040b501080aa36080815802101,
  0x54080827e021013a6c10104ad50184740be040012700f809d360808244021013a6c101045804202a9a1b,
  0x4081a300f00b45408e9b040818900f00b43a6c18106080420274d82020bb008404e9b040417501080b4,
  0x1080b45408e9b]))) (.fork (.fork (.tip (readGen [0x2a68d0e84] 14 143
  [0x6040805405f1b02f810001e003e02a9a1b060405801080b45408e9b04080305405f1d0308100009800c,
  0x3f004202a9a1d06040fb00f80aa6874d840207b808405a1d04040f401080b4546c181033803c02a9a1d,
  0xf80b43a6c181065404202d0e820207f807c05a1d546c201])) (.tip (readGen [0xd0d82] 11 140
  [0xf601f813a6c10102b403f02d0e820204d80820551d040406500f80b43608080c60210154741010078008,
  0x3f02a8e82020d2807e0551d040419f00fc0aa3a08082]))) (.tip (readGen [0xa8e82] 15 144
  [0x60d00be36061020007b007c0551d04040da01100aa6874181033da0188a80c43a0611b03082000208005,
  0x7c04eb4360c083])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x1d68d0d84] 2
  127 [0x686c181041c03e0274d8202049007c0551d0404090680611d0308d81840c0001c0210168a81010034005,
  0xf809d])) (.tip (readGen [0xa8e82] 12 140
  [0x3a6c18101a803e02d0e9b0604053011009d686c181008c04202a9a1d06040226805d1b02e8100007c01b,
  0x2063007c05534360c080f801e0154d0e9b080407500f80b43a6c18101cc03c02a9a1d060407200f80b4,
  0x1080b4546c18103b404202d151b06040e301100aa6874d840206a0088055343a0c081a601f0154d0e83,
  0x2d0e9b060414a01080b4546c18103e004402a9a1b06040f1680621b02f010003bd50188740c404000ee,
  0x20cc808c05534360c0832c01f0154d0d83020ca008c0551d04d0d82040c80078055343a6c201055403c,
  0x1f01547413436081034e01e013ad0d83020d3007c05534360c0833801a0154d0d83]))) (.fork (.tip
  (readGen [0xd152a3a74d86] 16 146 [0x5405f1b03081000234001])) (.tip (readGen
  [0xa8e9d68d0d86] 10 138
  [0x2a8d8202033008405a2a040406400f80aa68741810170042027551b060404800f00b4546c181004801b,
  0x546c10102e803e02d15023a6c10202d8042027551b06040b101080aa36080814a01f013a6c10101b8042,
  0x2d150202091008405a2a040411600f809d546c181030404202a8e8202060007c05534360c0817c01f01,
  0x1080aa687418105d004202d1502020b9807c04e9b040416700f809d36080827e01f0168a810104ac03e,
  0x3a06202000c734031150190740c4060018901100b45474181060804402a8e82020bf008405a2a0404176,
  0x3402f8e81886c0c206001a301080aa3a0808344a80c4])))) (.fork (.fork (.tip (readGen [0xd0e82] 5
  132 [0x2101686c10105a403e0274d82020ac807c0551b040410b01080aa3a080820c01f0168a810100e0005]))
  (.tip (readGen [0x343aa8d84] 14 143
  [0x2a8d820206c80880551b04040ca01100aa686c181028003e02d151b060407800f00b4546c181009800b,
  0x53804202a8e9b060412d011809d54d0d840207e008404eaa360c081f6a80ca36065023a6c10103dc03c,
  0x1100b45408e9b04081955405f1b02f8100]))) (.tip (readGen [0x343a74d84] 14 143
  [0x3081000339501846c0c204000cd00f80b4546c181016004202d0e9b06040305405f1d030810000ac005,
  0x680612a])))) (.fork (.fork (.fork (.tip (readGen [0xd0e82] 15 146
  [0x3e02a8e8202044807c04e9b040402e00f80b436080805a01f0168a810100a4004])) (.tip (readGen
  [0x1d68d0d84] 14 143
  [0x6040ce01080aa3a6c1810200042027551b06040583a05f1b02f810000c004202d15023a6c1020098008,
  0x3e02d151d060419501080b43a080825c021013a6c101036403e0275a1b]))) (.fork (.tip (readGen
  [0x343a74d84] 11 139
  [0x546c18101bc03f02a8e9b060406501040aa3a6c181011404202d151b060402101080aa3a6c181007800b,
  0x3a6c181067c03f02a8e9b060417b01040aa3a08081c401f81686c10102c9a017ea80bf04000ad01040b4,
  0x3f02a8e9b06041a500fc0aa])) (.tip (readGen [0x7552a68d0d86] 16 146
  [0x2f8e81846c0c208001b100f80b45408e9b04080d100f00b43a6c181020c03e02d15023a6c10200d0004,
  0x680612a])))) (.fork (.fork (.tip (readGen [0x2a68d0e84] 14 143
  [0x604080680612a030810001e1a01846c0be040006d01100aa686c181016003c02d15023a6c10200c0011,
  0x4040f400f00b45408081b201e0168a8d8302067007805a2a04040ca01100b4546c181028004c02a9a1d,
  0x8405a2a0474d8204096809405a1d546c20103f003e02a9a1d06040fb01380aa6874d840207b807005a1d,
  0x3c0274d82020d5807c05534360c0829cd00be3606102000a400])) (.tip (readGen [0xd0d82] 7 134
  [0x1080aa3a08082b801f013a6c10104e403e0275a1b0604112010809d3608082220210168741010178008,
  0xd00c43a0611b02f818005b803e02d0e82020b680840551d040415f]))) (.tip (readGen [0xa8e9d68d0d86]
  10 138 [0x7c0551d040417e01080b454080825601f013aa8d8302058807c04e9b040405001080b4546c1810048007,
  0xd00be5405f1d02f8d817c100031201f0168a8e83020c100]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0xa8e9d68d0d86] 10 138
  [0x3e02d150202091007c0551b04040c201080aa686c18102f80420274d82020101b02f00800074005])) (.tip
  (readGen [0xa8e82] 7 134
  [0x8405a2a04040e700f80b4546c181037804202d15020205c008405a1d040406101080b43a6c181010000e,
  0x1100b43608082b8021016874101049003e02d0d820208faa0308e8184080023c01e0154d0e830208900,
  0xf80b436080830c0220154741343608102dc01e0154d0e83020b1008805a1b040415f]))) (.fork (.tip
  (readGen [0x1d68d0d84] 12 141
  [0x1f815474101067004102d1502020c880840551d04040f1010809d3608081920210168a8101008c005])) (.tip
  (readGen [0xa8e9d68d0d86] 13 142
  [0x686c1810391501786c0bc04000d5540621b031010001fd501786c0bc040007e011009d546c18101d8010,
  0x54d0d830207e808805534360c081f402201546c10103e403e02a8d8202079007c05a2a04040e501080aa,
  0x54080832601f0168a8e83020c9007c04e9b040414c01080b45408e9b040814700f00aa3a080825802201,
  0x1a017ca80be040019d00f00b4])))) (.fork (.fork (.tip (readGen [0xd0d82] 11 140
  [0x4202a8e82020bb807c04e9b040409e01080b43a080813801f01686c101018c004])) (.tip (readGen
  [0x2a3ad0d84] 8 135
  [0x7c080025201f013ad0d8302092b402f8e81786c0be06000e000f80aa360808176021013a6c10102cc00c,
  0x2f15017c6c0be060016000f80b45408e9b040813c010809d360808274021013aa8d8302099340308d81,
  0x1080b454080830e02101687410105fc04202d1502020b8b4]))) (.tip (readGen [] 17 147
  [0x3a05f1b02f810000d4001])))) (.fork (.fork (.fork (.tip (readGen [0xd0e82] 7 134
  [0xc401f0168a8e830208f34030950184740c2360610400089007c0551d360c0815201f01546c10100fc006,
  0x7c05a1d360c082dcd00c2540611d0308d818410002])) (.tip (readGen [0x343aa8d84] 9 137
  [0x274d8202076007c0551b04040af00f80aa36080808c02101546c101006804202d0e82546c102005400a,
  0xf809d36080831801f013a6c101062804202d1502020a82a02f8e8184080027c0210168a810104cc03e]))) (.tip
  (readGen [0xd152a3a74d86] 10 138
  [0x686c101019803e02a8d8202032007c0551d04d0d820402400840551d040404700f809d546c181005c011,
  0x846c0c402000be01080b4360808174021015474d830205b00840551d04040ac00f80b436080814a02101,
  0x20ba807c0551b040417300f80aa3a080826e01f015474d830209380840551b040411600f80b43608081,
  0x1f01546c10105d804402a8d82]))) (.fork (.fork (.tip (readGen [0xa8e9d68d0d86] 13 142
  [0x3cda017ca80c23605e03000422a0308e81886c0be060007f00f80aa3608080fa0210168a810101e4008,
  0x1080b4547418104c403e02a8e8202096007c05534360c081fa01f0168a8101])) (.tip (readGen [0xd0d82]
  10 138 [0x2a8e8202095807c04eb4360c08182021013ad0d8302058808404e9b04040ac01080b45474181007400a,
  0x2d151d060418901080aa6874181060804202d0e82020bf00840551d04041753a0611b030810005d003e, 0x42])))
  (.tip (readGen [0xd152a3a74d86] 15 146
  [0x840551b04041ae01080b43608081fc0210154741010340003])))))))) (.fork (.fork (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0xd0e82] 1 126
  [0x8405a1b0404091010809d3608080186c0c2020000800f80aa3a080800801f0168a8101000c005])) (.tip
  (readGen [0x3454a8e84] 15 145
  [0x1f01686c101040c03e02d150202080007c0551d04040db6805f1b02f81000224004]))) (.fork (.tip
  (readGen [0xa8e82] 16 146 [0x1a01846c0be040008301080b43a08080b401f01547410100cc003]))
  (.tip (readGen [0x7552a68d0d86] 11 140
  [0x6e0208168a8101026c03f0274d8202035807e05a1d040406500fc0b43a080808a01f016874101007800b,
  0x4041a500fc0b4540808348020816874101067c04102d0e82020bd807e05a1d040410d00f809d3608081,
  0x8205a1d])))) (.fork (.fork (.tip (readGen [0x2a3ad0d84] 11 139
  [0xca021013aa8d8302024b40309501826c0bf060004500f80b45408e9b0408021680611b03081000078020,
  0x474d8204037808204eb4360c080d60208154d0d8302034007c0551b040406768060aa02f8e81820c000,
  0x5a022013aa8d830204f007c055343a0c0813601f013aa8d830204d008205a2a0474d8204038807c05a2a,
  0x2d15023a6c102034804202a9a1b06040c401040aa360808186020813ad0d830205b807e04eaa360c081,
  0x52403c0274d82020a0b403055017e740c13605f840008680840551b04040e200fc0aa686c181038403f,
  0x68741010611a017ea80be3606083000bdb402f8e817c08002ee01f0168a811d3608102a8020813a6c101,
  0x4a0208154d0e83020d23402fd5017e740c13606184000cf808205a2a040419800f80b43a080830a01f81,
  0xd00be5405f1d0304d818610003])) (.tip (readGen [0xd0e9d54a8d86] 13 142
  [0x308d8184080028e021013aa8d830207200780551b040409f00f80b43608080d801f01686c1010150008,
  0xf80b45408e9b040819d00f009d36080833401f016874d83020c91d]))) (.tip (readGen [0x3454a8e84] 11
  139 [0x686c1020278042027551b060409c00fc0aa3a6c18101c403e02a9a1d060406301080aa3a6c1810084009,
  0x8405a2a360c082eed00c13a05f82000709d02f8d8184080018801f81686c101030c03e02a8e82])))) (.fork (.fork
  (.fork (.tip (readGen [0xd0e82] 13 142
  [0x4d0d820407d00840551d360c081aa021015474d830203f2a02f8e817c08000ec01f0168a81010148007,
  0x1f0168a811d3608103240210168a8d83020a3807c0551d])) (.tip (readGen [0x2a3ad0d84] 11 139
  [0x96021013aa8d83020249d02fcd817e080008a01f0168a811d360810042a80c23a05f1b03101800078015,
  0x360c081340208168a811d3608100e201f8168a811d3608100dea80c1360608200032807c05534360c080,
  0x38403f02d15023a6c102034804102a8d8202061807e04eaa360c0815a021013aa8d830204f007c04eaa,
  0x5eda017c6c0be0400177010409d36080829201f013a6c1010505501826c0c1040010d00fc0aa686c181,
  0x3a0611b03081000694e81846c0c2040019f5405f9d0304100]))) (.fork (.tip (readGen
  [0xd152a3a74d86] 4 130 [0xf80aa3a08082d002101686c101041403e02a8d8202051b402f0080002c004]))
  (.tip (readGen [0x1d68d0d84] 11 139
  [0x3a6c18101a004102d151d060406500f00b43a6c181018c03e02a8e9b060404b00fc0b454741810114017,
  0x6040c400f009d686c1810278e81846c0c2040009c5405f9d02fc100026c03f027551b060406f01080aa,
  0x60414000fc09d3608082700208168a8101045c03f02d151d060410d00fc0aa3a6c181038403e02a8e9b,
  0x20c7808205a2a040418400fc0b4547418105ec04202d151d0604177010809d546c181055003e027551b,
  0xf80b4547418106955017c740be04001a400f80b45474181067c03f02d0e82])))) (.fork (.fork (.tip
  (readGen [] 9 137
  [0x10c0420275a1b060401b00f80b43a0808034d00c2540611d0308d817c100002a021015474101004400c,
  0x43c03e02a8e8202075007c05a1b04040bf01080b43a080816002101687410102bc04202a8e82686c102,
  0x7805a1b040417c00f80b4360808250021015474101])) (.tip (readGen [0xd0e82] 8 136
  [0xde01f01686c10104c804202d150202092807c0551d04040e801080aa36080809e01f0168741010050006,
  0x10809d3608082]))) (.tip (readGen [0xd152a3a74d86] 12 140
  [0x203980880551d360c080d4d00bc360620200034807805a2a3a6c201009003e02a8e82686c102008800d,
  0x900551b04040e601200b45474d840206a00840551d04d0d8204063807c05a2a360c080f8021015474d83,
  0x7c05a2a360c0832802101687412a36081032201e0168a8e9b0804155540611b030810003e1a01]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0xa8e82] 11 140
  [0xf60210168a8101031003f02d0e820205b807e05a2a040406800fc0b43608080ca0210168a8101012c008,
  0x4102d0d82020d2808205a1b040419f01040b43608082])) (.tip (readGen [0xd0e82] 8 136
  [0x3a01f01546c101045404202a8e820205c807c05a1b04040ab01080b454080807a0210168741010050006,
  0xf809d3608082]))) (.fork (.tip (readGen [0xd0e82] 3 128
  [0x308100042003e02a8e82686c102028804202a8d820204a008405a2a0474d820401b1b02f80800040005,
  0x6805f1d])) (.tip (readGen [0x7552a68d0d86] 14 144
  [0x4202d0e82020d6807c055343a0c081ee01f013a6c10101e004202d15023a6c10200b0004])))) (.fork (.fork
  (.tip (readGen [0x2a68d0e84] 14 143
  [0x6874d830203db402f950184740c406000783a05f1b02f8134540808058740be3605f02686c10100a000a,
  0xa4007c05a1d546c20103f003e02a9a1d06040fb01080aa6874d840207b807805a2a360c0814002101,
  0x8405534360c0829cd00c23606102])) (.tip (readGen [0xd0e9d54a8d86] 9 136
  [0x2d003e02a8d820204eb40308d818408e9b040404301080b45408e9b040801c00f009d686c1810044019,
  0xf809d686c18103a803e02a8e9b06040bf00f009d546c18102f403e027551b06040bc3a0611b0308100,
  0x7c080026a740c2360610200099807c0551d360c08250740c2360610268a810104980440275a1b060410f,
  0xac01f0168a8101054ce81846c0c204001503a05f1b02f8100053ce81846c0c204d15020209f1d02f8d81,
  0x5408e9b040818801080b43a6c18106000420274d82020b91d0308d818408002c601e0168a811d3608102,
  0xf80b45408e9b040818d01080b45408e9b040818c01080b4]))) (.tip (readGen [0x343aa8d84] 12 141
  [0x310d817808001a802201546c101034c03e0274d820203e008405a2a040406a6805e1b02f01000090008,
  0x10809d3608083280210168a8101052c04402d1502020a51d])))) (.fork (.fork (.fork (.tip (readGen
  [0xd0d82] 16 146 [0x2101686c10100cc001])) (.tip (readGen [0x343a74d84] 9 137
  [0x7c0551b040413300f809d36080825002101686c1010134003]))) (.tip (readGen [0xd0e82] 12 140
  [0xf80b4546c181050da017c740c204000c76805f2a02f8e817c6c0c2080002201100b45474181007c008,
  0x7805a2a0474d82040d000880551d360c0833201f015474d83020cb340310d81880951b0404155]))) (.fork (.fork
  (.tip (readGen [0xd0e82] 13 142
  [0x2d0d8202066007c0551d360c080fea80be3605f020003b008405a2a04040745405f1d030810000a8007,
  0x1f0154741343608101fa02101547410103e403e])) (.tip (readGen [0x2a3ad0d84] 10 137
  [0xf80aa36080814c01f0168a811d3608100dc01f0168a811d360810040740be3605f02686c1010048012,
  0x400122540611d02f8100045803c0275534361008182740be3605f02546c10102f8d817804e9b04040b6,
  0x30812a3a08082e8d00c25405f02000b9807c04eaa360c0826ea80be36061023a6c101049d501846c0be,
  0x540808312740c2360610268741010609a0184a80be3a05f1b02f820005d9501846c0be04001753a0611b,
  0x1d02f8d817c09a2a04041a33a0611b0308134]))) (.tip (readGen [0x3454a8e84] 14 143
  [0x4050340311501906c0c4060008000f80b4547418101e004402a8e9b060405800f009d546c18100c000e,
  0x2f0d818808001ea01e0168a810103d003c02a8e82686c102033803c02a8e820206500780551d04d0d82,
  0x9c01f013aa8d8302096aa02f8e817c09a1b04040fc540611d030810003ece81746c0ba04a8d820207baa,
  0x840551d360c082])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xd152a3a74d86] 4
  130 [0x20b4007c05a1b040410501080aa360808146022015474134360810098a80c43a0621b0310180002c006,
  0x1e01546c10105c004202a8e82])) (.tip (readGen [0x343aa8d84] 5 131
  [0x360810234a80be3a05e1b02f8180042c044027551b0604106010809d36080814e01f0168a810100e4007,
  0x420274d82020ae80780551d360c082b20220168a811d]))) (.fork (.tip (readGen [0x2a3ad0d84] 16
  147 [0x1e01687410106c404202a8d8202046808805a1b040408b011009d3608080ae01e01547410100bc005]))
  (.tip (readGen [0xa8e9d68d0d86] 10 138
  [0x8404e9b040406e010809d3608080a001f013aa8d8302024007c05a2a040404200f80b4546c1810048013,
  0x2d15020208b008404eaa360c0818201f015474101030004202a8d820205d008405a2a0474d820405b00,
  0x274d82020b3808405a2a0474d82040a8808404e9b040413f00f80b45408082560210168a8101048803e,
  0xd00c23a05e1b02f8180068ce817c6c0be040018e680612a0310d817c0c0031201f0168a810105d8042])))) (.fork
  (.fork (.tip (readGen [0xd0e82] 12 140
  [0x78a80bc040007000f00b45408e9b04080236805f2a02f8e81846c0c6080002201080b45474181007c016,
  0x3a0611b02f8200031da0184740c204000c601080b4546c18101cda0188a80c43a05e1b02f020001c9a01,
  0x3a6c18103c403c02d151d06040ee6805e2a02f0e81786c0bc08000d33a05e1b02f01000325a017ca80be,
  0x20d00c43606202546c101055403e02d151b060414b00f00b4546c181052803e02d151b060414300f00aa,
  0x474d82040d300840551d360c0833801e015474d83020ca008405a2a0474d82040c8807c05a1d360c083,
  0x21016874d83020d3808805a2a])) (.tip (readGen [0xd0e9d54a8d86] 13 142
  [0x260208168a8101053003f0274d8202072807c0551b040409f00f80b43608080e802081686c1010150006,
  0xf809d3608083]))) (.tip (readGen [0xd0e82] 15 144
  [0x474d82040d8008405a1d04040da5405f1b0308100033da01846c0be04000cb00f80b454741810208005,
  0x8405a2a])))) (.fork (.fork (.fork (.tip (readGen [0xd0e82] 14 144
  [0x1080aa3a080810a021013a6c10100c0e81846c0be040002c01080b436080805601f0168a81010098005])) (.tip
  (readGen [0x2a3ad0d84] 10 137
  [0x54d0d8402024340310e81880800088d00be3a05f025474101005d5017c740be3605e03686c1010048017,
  0x205f007c04eb4360c0816a01f013aa9a1b08040b101080aa686c181029550184740be0400064010809d,
  0x7e021013ad0d830209b3402f008004ada017c6c0be040012200f80aa68741810301a017c740be04a8d82,
  0x4001766805f1d02f812a3a08082e8d00c23606102000b9807c04eb4360c082cc01f0168a811d3608102,
  0x3a0610268a8101062403e02d0e82020c1aa02f8e818409a1d040418201100aa687418105f8e817c6c0c2,
  0x84055343a0c08344a80c6]))) (.fork (.tip (readGen [0xa8e82] 9 136
  [0x200e008404eaa686c201006c04202a8e820200c340308d81840951d04040156805e1b02f0100004401b,
  0x2f403e02d151b06040bc01080b43a6c18102d004202d1502020521b03100b43608080860210154d0d83,
  0x54d0e9b0804126680611b0308100043da017c6c0be04000ea00f80aa3a09a1b04080bf00f00b4546c181,
  0x54004202a9a1d36100827c01f016874d830209a808405a1d360c0826601e01547413436081025002101,
  0x7c0551d04d0d82040be008405a1b040417201080b43a6c181058c03e02a9a1b060415601080b43a6c181,
  0x7c05534360c0831a0210154d0d83020c6008405534360c08310021013ad0d83020c000])) (.tip (readGen
  [0x1d68d0d84] 15 145
  [0x4040db00f809d686c181034003e0274d8202065807804eaa360c080aca80be3a05e1b02f818000b8008,
  0x4202d151d06041ae00f80b4540808358022015474d830207f008404e9b])))) (.fork (.fork (.tip
  (readGen [0xd0e9d54a8d86] 13 142
  [0x32004402d15023a6c10201f8e81886c0c4040007700f80b43608080a4740c4360620268a8101009c00e,
  0x78740c4040014400f009d546c18103e803c0275a1b06040f001200b45408e9b04080d500f00aa686c181,
  0x40819d00f00b45408e9b040819701080b43a6c1810649501886c0bc040014d540611d02f8100051d501,
  0x1080b45408e9b])) (.tip (readGen [0xd0e9d54a8d86] 6 132
  [0x360c0822001f013ad0d8302087008404eaa360c081ba01f0168a811d36081015001f0168a810100f800a,
  0x20016b00f80aa686c181058403e0274d82020adb402f8d817c080024601f013ad0d830208e008405534, 0x6c0c4])))
  (.tip (readGen [0xa8e82] 10 138
  [0x7c05534360c0831201f01687410104d804202d0d8202095807c0551d0404016540611b03081000048005, 0x0])))))
  (.fork (.fork (.fork (.fork (.tip (readGen [0xd0e82] 10 138
  [0x2f0080030404202a8e82686c10202f804202d0d820204c808405a1d360c080b802101546c1010080006,
  0x3e02a8e82020611b])) (.tip (readGen [0x2a3ad0d84] 6 133
  [0xd60210168a8101057804202a8e82020ad008404e9b0404123010809d36080824002101686c1010438006,
  0x10809d3608082]))) (.fork (.tip (readGen [0x343a74d84] 12 141
  [0x7c05a2a360c081a801f015474101031404202d151b060407500fc0aa3608080d402101686c1010088006,
  0x4102a8d82020a180])) (.tip (readGen [0x2a3ad0d84] 14 143
  [0x4040fc5405f1b02f81345408081ee02101686c10103d003c02a9a1b060408000f809d686c1810098008,
  0x8405a1d04041ab680611d0308100065403e02a8e82020973402f8d817c0951b])))) (.fork (.fork (.tip
  (readGen [0x2a68d0e84] 17 147 [0x6805f1b0308100016c001])) (.tip (readGen [0xd0d82]
  7 134 [0x3606102000b7007c04eb4360c082c4021015474101057c03e0275a1b060411200f80aa3a6c1810378005,
  0xd00c2]))) (.tip (readGen [] 16 145 [0x1a01846c0be04000dc3a05f1b02f810000cc002]))))
  (.fork (.fork (.fork (.tip (readGen [0x343aa8d84] 5 131
  [0x3608082bad00c4540611b0308180042c03e0274d8202053808405a2a040403901100b4546c18100e0007,
  0x3c02d15023a6c10205e003c02a9a1b060416900f809d])) (.tip (readGen [0xd0e9d54a8d86] 9 136
  [0x40412a3a0611b030813454080824c01f013aa8d830205e808405a2a0404051010809d686c181004400e,
  0xac01f01686c10105195017c740c204d15020209f1d02f8d817c080026ad00c2540610200099807c04e9b,
  0x474d82040c4008405a1d360c0830201f016874d83020c01d0308d818408002c601f0168a811d3608102,
  0x8405a2a]))) (.tip (readGen [0x3454a8e84] 11 139
  [0x2d0d820207100820551d04040b2010409d546c181026c04102a8e9b060406f00f80aa6874181018c007,
  0x4102d151b06041a501040b4546c181067c041]))) (.fork (.fork (.tip (readGen [0x2a3ad0d84] 15
  145 [0x7804eaa360c081a0740b8020008a01080aa687418100b8048027551b060402d011809d686c18100a400b,
  0x540621d032818004c003c02a8e820209780780551b040410301200aa686c18103f804402d0d820207b00,
  0x3402f0e8178080035cd00be])) (.tip (readGen [0x2a3ad0d84] 9 137
  [0x3a6c102049803e02d150202076008405a1b04040ea6805f1b02f8100010c03e02a8e82686c102005400c,
  0x20b1807c04e9b040414f01080b45408e9b040813e010809d36080826602101547410104a003e02d1502,
  0x1080b454080831a0210168a8101062003e0274d82]))) (.tip (readGen [0xd152a3a74d86] 14 144
  [0x7c740be04000fc01080b43608081f6021015474101033403e02d151b060408800f80aa3a6c18100a0006,
  0x1f01546c10106b5501]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0xa8e82] 2 128 [0x8405a1b040409600f80b454080801201f016874101001c003])) (.tip (readGen
  [0x3454a8e84] 6 133 [0x840551b040417900f80b454080821c02101547410100f0003]))) (.fork (.tip
  (readGen [0x2a3ad0d84] 15 145 [0x840551b040408c00f80b436080810e02101547410100c8003]))
  (.tip (readGen [0x2a3ad0d84] 8 135
  [0x1080aa3a09a1b040806201100b45408e9b040804f010809d686c18100f403c02a8e82686c1020050017,
  0x54d0e830208e807c05a1b04040e9680611d0308d81880c001c00210154d0d830205c807c04e9b04040b3,
  0x3a6c10104d003c027551b06041325405f1d02f810004a40460275a1b060412500f80aa3a080824202101,
  0xb0007c04e9b040415200f80b45408e9b040813d00f80b45408e9b040813c010809d36080827402101,
  0x3605f02000cf008405a2a040418b01080b454080830ea80ba3a05f1b02f018005e9a0184740c63606403,
  0x740be])))) (.fork (.fork (.tip (readGen [0xd0e82] 10 138
  [0x2a8e8202033008405a1d360c080b8740c23605f0200024008405a1b040404701100b45474181004800f,
  0x59803e02d151b060415101080b454080826c01f013a6c1010301a0184a80c23a05f1b02f820002c403e,
  0xf80aa3a6c181063803e02a8e9b060418900f00b45408e9b040818200f809d3608082fc01f0168a8101,
  0x7c04e9b04041a2])) (.tip (readGen [0x2a68d0e84] 10 137
  [0x2d15020204c008405a1d360c080c8a80be3605f0268a8101012150184740c2360620368741010048010,
  0x6874d8302095aa0308d818409a2a04040c1540621d02f8d81840da2a04040b100f80b4546c181026403e,
  0x5f95017c6c0be04d0d82020a8808405534360c0827e0210168a8d830209baa0308e817c080026c02201,
  0x4202a9a1d36100831c021013a6c101060da0178a80be3605f033a6c101060803c02d15023a6c102]))) (.tip
  (readGen [0xd0e82] 13 142
  [0x360c080fe021015474d830203f2a0308e817c6c0bc060007601080b45408080d80210168a81010150012,
  0x4080e43a0621b0310100035c03e02a8e9b06040d56805e1b0310100032004402d0d820204f80880551d,
  0x274d820209600880551d04d0d820407e80840551d04d0d820407d007c0551d04040f200f80aa3a09a1b,
  0x1e016874d83020d4808404e9b04041a801100aa3a6c181065c04602d15023a6c102064803c])))) (.fork (.fork
  (.fork (.tip (readGen [0x2a68d0e84] 15 145
  [0x4202d0e8202043808405a2a04040313a05f1b030810000a4003])) (.tip (readGen [0x343aa8d84] 10
  139 [0x8404e9b04041a301080b454080824e02101546c1010120003]))) (.fork (.tip (readGen
  [0xd152a3a74d86] 11 138
  [0x54741010125a0182740bf04a8d8202022807805a2a3a6c2010085a0184740be3606203546c101007801c,
  0x3608080ca020813aa9a1b08040635405f1b02f8134360808096020815474134360810094740c13606082,
  0x3a6c20101c403f02d151d3610080dea80c13606082686c10101a1a0184a80c20400067680609b02fc12a,
  0x686c10202c8e817e6c0bf04a8e82020569d0308d81840951d040409e01100b43aa8d840204e008405a2a,
  0x3a6c1810505a01826c0bf04a8d8202086808205534360c08218d00bf540609b0308180038803f02a8e82,
  0x3a0951b040818500fc0b43a0951b04081843a0609b02fc12a3608082f601f0168a8e9b080415400f00aa,
  0x3606102546c101069404102d0eaa361008348740c13606082546c101067c041027551b060418f00fc0b4, 0x740c2]))
  (.tip (readGen [0x7552a68d0d86] 13 142
  [0x407d0078055343a0c081aa01e0154d0e830203f008405a2a0474d820403b007c04eaa686c201009c006,
  0x3402f95017c740be3606104000c9008405a1d04a8d82])))) (.fork (.fork (.tip (readGen
  [0x3454a8e84] 11 139
  [0x540610200025807e0551d040404a00fc0b4546c181011404202a8e9b060402100f80b4546c1810078010,
  0x204e007e0551d360c080e2d00bf5405f1b030418001a003e02d0d82020338082055343a0c080c6d00c2,
  0x67c04102d151b060417b00fc0b454080821801f815474d830206934030950184080018801f013aa8d83,
  0x4102d151b06041a501040b4546c181])) (.tip (readGen [0x2a68d0e84] 11 139
  [0x68a8101012803f02d151b060404901080b43a6c181011404202a9a1b060402101080b43a6c1810078019,
  0x360c0813401f8154d0d8302038808205534360c080ded00bf360608200035808205a2a3a0c080c602081,
  0xfc0b454080816401f8168a8d8302056808405a2a0474d820404e007e05a2a0474d820404d808405a2a,
  0xf80b43a6c18105dc03e0274d820208b808205a1d040410c01040aa686c1810349a017ea80bf04000b7,
  0x2d15023a6c102069003d02d0e9b060419f00fc09d36080830a01f013a6c101061003e02d0e9b060417b,
  0xf40b43a6c1810694041]))) (.tip (readGen [0x2a3ad0d84] 13 143
  [0x2a8d820207d008405a2a04040d501080b45408080fc021013a6c10101dc04202d15023a6c102009c006,
  0x21016874101064803e]))))) (.fork (.fork (.fork (.fork (.tip (readGen [] 11 139
  [0x1040b43a6c18102b40410275a1b060409b00f80b43a6c1810269a017ea80bf3a05f9b0304200018c008,
  0x820551d04d0d82040d280820551d04d0d82040cf80820551d04d0d82040bd808205a1d04040b2])) (.tip
  (readGen [0x2a3ad0d84] 11 139
  [0x360c08092d00c1540609d02fcd817e100008a01f0168a811d360810042a80c23a05f1b03101800078018,
  0x1ac04102a9a1b060406801080aa3608080ce0208154741343608100c601f0154d0d8302025808204eaa,
  0x27551b06040ad01080aa68741810270042027551b060409a01040b45408e9b0408071010409d686c181,
  0x2fce818208002f601f816874101045ce81826c0c1040010d01040b436080821802081546c101038803f,
  0x54d0e83020d22a02fce81826c0c2060019f01040aa3a080831e01f816874101061403f02d0e82020c22a,
  0x1d030cd8186080034a02081]))) (.fork (.tip (readGen [0x2a3ad0d84] 3 129
  [0x1201f0168a8101041003e02a8d8202051008405a1d040403600f80b43a080801e01f01546c1010028006,
  0x10809d3608082])) (.tip (readGen [0xa8e9d68d0d86] 13 142
  [0x206baa0308d818408001aaa80bc3605e020003faa02f8e81786c0c2060007e010809d546c18101d8010,
  0x40a380880551d040412c00f00aa686c18103f403e02a9a1b06040fa01080aa3608081e401e013aa8d83,
  0x3a0611b02f8200067404402d1502020cd3402f0e8178080032e01e0168a8e83020c9007c05a2a0474d82,
  0x88055343a0c0835201f01547410106a1a0184a80c2])))) (.fork (.fork (.tip (readGen [0x343aa8d84]
  16 147 [0x7c0551b04040d100f80b45408080ae02101546c10100d0003])) (.tip (readGen
  [0xa8e9d68d0d86] 10 138
  [0x210168a810105d40420274d82020b380840551b04040ba540611b02f81000074004]))) (.tip (readGen
  [0x343a74d84] 14 143
  [0x5c021015474101040403e02d0d820206c9d02f8d818408001b0740c23606102000671b02f008000ac007,
  0x4202a8e9b06041af00f809d3608082])))) (.fork (.fork (.fork (.tip (readGen [0x7552a68d0d86] 4
  130 [0x208caa0308e818408000ba01f0168a811d36081009801f013a6c10100dc03e02d0e82546c102002c007,
  0x1100b43a08082e00210168a8101055c04202d0e82])) (.tip (readGen [0x2a68d0e84] 11 139
  [0x2fc10001ac03f02d0e9b060406501080b45474181018c03f02d0e9b060404500f80b43a6c181007800d,
  0x4355017e740bf3605f030005b807e05a2a04040b200fc0b4546c18102b404202d151b060409a3a05f9b,
  0x1f8168a811d360810348020813a6c101061403e02a9a1b060414000fc0b43a6c181]))) (.tip (readGen
  [0xd0e9d54a8d86] 11 140
  [0x8001f813a6c101043403f02d0d820205b807e05a2a040406f00fc0b43608080d601f81546c1010124008,
  0x3f0274d82020d2807e04e9b040419f00f80b45408082]))) (.fork (.fork (.tip (readGen [0xd0e82] 14
  144 [0x840551d04040fb01080aa3a6c18103dc03e02d0d8202066807c05a2a0404078540611d02f810000b0006,
  0x840551d04d0d820407e00])) (.tip (readGen [0x2a3ad0d84] 11 139
  [0x27551b06040496805faa02f8e81826c0c2080004501100b45408e9b04080215405f1d0308100007801c,
  0x8205a2a0474d8204037807e05534360c080d0d00c1540611b0304180019403e02a8e82686c102018c03f,
  0x360c08188020813aa8d8302056807c04eaa360c0813c01f0154d0e830204e007c05a2a0474d820403880,
  0x20a0807c05a2a0474d82040a02a0304d8182080021a01f81686c101043003e02a8d8202071007c05534,
  0x4041846805faa0304e817e6c0bf080017b6805f1b02f810005dc04202d15023a6c10205500420274d82,
  0x6805faa0304e817e6c0bd080019f00fc0b454080833001f815474101063c04102d0e82020c2808205a1d,
  0xd00bf3a05f1b02f4180069403e02a9a1d06041a4]))) (.tip (readGen [0xa8e82] 16 146
  [0x1f013ad0d83020d8807c0551d04040dc01100aa68741810345a0188a80c43a0611b0308200020c004])))))) (.fork
  (.fork (.fork (.fork (.fork (.tip (readGen [0x1d68d0d84] 3 129
  [0x3e02a8e8202082008405a2a040403600f809d36080802001f0168a8101003c004])) (.tip (readGen
  [0xa8e82] 7 134
  [0x2f8200047804202a9a1d060411200f80b4546c181037803e02a9a1b06040a901080b43a6c1810100008,
  0x7c0551d04d0d82040b70084055343a0c082c402101686c101057da017ca80be3a05f1b]))) (.fork (.tip
  (readGen [0xd0d82] 1 126
  [0x6805f010004a807c04e9b040409100f80aa3a080811e01f0168741010030004])) (.tip (readGen
  [0xa8e9d68d0d86] 11 140
  [0x36021013a6c10101bc03e02a8d8202034007e05a2a040406501080aa36080809601f8168a8101011400d,
  0x40419f01080b45408082f6022013a6c101050004102d15020208680840551b04040c401080aa3a08081,
  0x220168a8101069404102a8e82020d2008605a2a])))) (.fork (.fork (.tip (readGen [0x343aa8d84] 8
  135 [0x1180b45408e9b04080e000f80aa36080815c02101687412a3608100c4d00c23a05f1b02f0180013c011,
  0x68a811d3608102520220168a8d83020929d0308d8184080022a021013a6c10103ac042027551b06040e8,
  0x3a6c1020580e81846c0c2040013d6805f1d030810004f004202d15020209a007c05534360c0826401f01,
  0x7c05a2a0474d82040cf007c04e9b040418700f80aa3a6c18105bc04802d1502])) (.tip (readGen
  [0x343aa8d84] 15 145
  [0x2a8d820206d808405534360c081a001e01546c101032da01846c0c2040005600f80b4546c18100a4007,
  0x4402d15023a6c10206b804202d15023a6c10204c0044]))) (.tip (readGen [0x343a74d84] 15 145
  [0x7c05a1b04040cf00f80aa3608080b2021013a6c10100c8003])))) (.fork (.fork (.fork (.tip
  (readGen [0x1d68d0d84] 16 147 [0xf809d36080806802101687410100bc002])) (.tip
  (readGen [0xd0d82] 15 144 [0x1f0154d0e83020d8007c05a1b04040da00f809d686c181033c003])))
  (.fork (.tip (readGen [0xd0e82] 9 136
  [0x36061023a6c101006da0178a80be36061030000d2a0320e819009a1d040401501100b45474181004401d,
  0x40409d00f80b43a6c1810181a0184a80c2040004d680611d02f8100011804402d151d361008086d00c2,
  0x2d151b06040b4680632a0310d81840c00160d00c2540611b02f018002bc03e02a8e8202052007c05a1b,
  0x4a004402d151d060410f00f80b4547418103a804202a8e82686c10202f404202a8e82686c10202f003e,
  0x2d1502020a33402f8d817c0951b040413e01100b4546c18104d403c02d151b060413300f80b43a6c181,
  0x36081030201f0168a811d36081030001f013a6c10105f403e02d0e9b060417c00f80b4546c1810540042,
  0x21015474d83020c6807c0551d360c0831801f0168a811d])) (.tip (readGen [0x2a3ad0d84] 16 147
  [0x8405a1b040408300f809d3608080ae02101547410100bc003])))) (.fork (.fork (.tip (readGen
  [0x343aa8d84] 11 139
  [0xc6021013aa8d8302025807e05534360c080920208168a811d36081008aa80be3a05f1b02f01800084015,
  0x8208000e2a80c1360608200037807e04eaa360c080d001f8168a811d3608100ca02281687412a3608100,
  0x69008804eaa360c081880210154d0d830204f007c0551d360c081380230154d0d830204d3402fce81,
  0xaa008405a2a04041413a0611b0308100050004102a8d820209c008204eaa360c081c2a80c13606082,
  0x4102a8e9b06041a4010409d360808330740be3605f02])) (.tip (readGen [0xd0d82] 8 136
  [0x2101687410105bc03e02a8e82020b0007c04e9b040413200f80b43a080823a01f013a6c10102ac005]))) (.tip
  (readGen [0xa8e82] 13 142
  [0x1100aa686c18101fc04202d15020203e807c05a1b040407901040b43a08080d8021016874101015000b,
  0x3401f01686c101064c04202d151b06040fd00fc0b45408081e4d00c23605f0200078007c05a1b04040e5,
  0x1080b43608083]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x2a3ad0d84] 12 141
  [0x474d820406a007c0551b04040c501080b45408e9b040807500fc09d3608080d402101686c101007c006,
  0x410274d82020a1807c05a2a])) (.tip (readGen [0xa8e82] 8 136
  [0xf402201686c101058004202d0e8202092807c05a2a04040e801080b454080817202101687410100f4007,
  0x7c05a1b040419e00f80b43608082]))) (.fork (.tip (readGen [0x343a74d84] 12 141
  [0x9401f81547410103b403f02a8e8202071808405a1b04040c901040aa3608080a602101686c1010088006,
  0x1080aa3608082])) (.tip (readGen [0x2a3ad0d84] 9 137
  [0xf80b43608081d401f01546c10102f5a0184a80be3a0611b0308200010c04202a8e82686c102005400c,
  0xf80b45408082ac022013a6c101053c03e0274d820209a807c0551d040412801100b45408e9b0408126,
  0x210168a8101062004202d0e82020c0808c04e9b0404163])))) (.fork (.fork (.tip (readGen
  [0x1d68d0d84] 8 135
  [0x7c0551d04041713a0611b02f810004740420274d820204b808405a1d040405f3a05f1b03081000064005, 0x0]))
  (.tip (readGen [0xa8e9d68d0d86] 7 134
  [0x68a8d830208f007c04eaa360c082240210154d0d830206f2a0308d81840800152021013a6c10100fc007,
  0x3e027551b060416200f80b45408082be02101]))) (.tip (readGen [0xd152a3a74d86] 8 136
  [0x7c0551d040413201080b43608081d002101546c1010380003])))) (.fork (.fork (.fork (.tip
  (readGen [0x343aa8d84] 7 133
  [0x1080b4546c181018403e02a8e9b060405e540621d0310d81880da2a0404040680612a030810000fc014,
  0x604111010809d546c181039c03a02755343610081bc021013aa8d830205c2a02f8d817c08e9b04040a9,
  0x546c181049003e02d15023a6c102047c03c0275a2a36100823cd00be3605f02546c101044803e02a9a1b,
  0x1180b45408e9b040815f01080b45408e9b040815c6805f1d030810004ec04202a9a1b060413901080b4,
  0x1f0168a811d36081030c021015474d83020b6b402f0d81780951b0404162])) (.tip (readGen
  [0x343aa8d84] 10 139
  [0x1f013a6c101063803c0274d82020c4808405a2a040415100f80aa36080816202101546c1010120005]))) (.tip
  (readGen [0xd152a3a74d86] 11 140
  [0x1a01f81547410102b404102a8d8202032807c05a1b040404b01040aa3a080809202101546c1010078007,
  0x7e0551b040417b01040aa3608082]))) (.fork (.fork (.tip (readGen [0xa8e9d68d0d86] 14 144
  [0x2a9a1b06040fc01080aa3608081f6a80be3a05f020007bb402f95017c08001100208168a810101e8008,
  0x7805a2a04041ad00fc0aa3a080825a01f01546c101040803e])) (.tip (readGen [0x1d68d0d84] 11 139
  [0x1040b454080830a01f013aa8d83020a0008204e9b04040b201040b454741810194004]))) (.tip
  (readGen [0x3454a8e84] 16 147 [0xf80aa3a08081a201f0168a8101020c002]))))))))) (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xa8e82] 1 126
  [0x1080b436080811e6c0c2020000601080b4540808008021016874101000c004])) (.tip (readGen
  [0xd152a3a74d86] 15 144 [0xa80c23605f02000819b03100800230002]))) (.fork (.tip (readGen
  [0x2a3ad0d84] 15 145 [0x7c05a1b0404082010809d3608080b201f01547410100c8003])) (.tip
  (readGen [0x7552a68d0d86] 10 138
  [0x36081016201f0168a811d36081009001f016874101011004202a9a1d060401d01100b43a6c181004800e,
  0x7c04eb4360c082a201f013ad0d8302093808405a1d04a8d820405f007c04eb4360c0816c0220168a811d,
  0x2a9a1d060418e01080aa68741810625501846c0be040018201080b43a08082ea0210168a8e83020ba00, 0x42]))))
  (.fork (.fork (.tip (readGen [0x2a3ad0d84] 10 137
  [0x8409a2a040401d3605e015474101005c04202a8e82686c102005950178740be3605f03686c1010048018,
  0xb80210168a811d3608100a0021013aa8d8302023aa0308e817c0800088a80be3a05f02000211d02f8d81,
  0x546c101029803e027551b060409901080aa686c1810199a01846c0be04000646805f1d02f812a3a08080,
  0x7c6c0be04a8d820205f008405534360c08174d00c254061023a6c10102d803e027553436100816202101,
  0x12740be3606102000bab403095018408e9b040415100f80b45408e9b040813f6805f2a02f810004ace81,
  0x150184740be04d1502020d19d02f8d817c09a2a040418e540631b02f81345408083])) (.tip (readGen
  [0xd0e9d54a8d86] 12 140
  [0xf80aa686c18101c1a017ea80c13a05f9b02fc200014c04202d0e9b060402300f809d686c181007c013,
  0x2a9a1b06040d300fc0aa686c181031c04102a9a1b06040c6680609b030410001cc04202a9a1b0604072,
  0x40014b6805f1b02f8100052950182740bf040014201080b45408e9b04080f100f809d686c18103b803e,
  0x2d0e9b06041a000f80b45408e9b040819901080b45408e9b040819601080b43a6c1810645a017e6c0bf,
  0x1080b43a6c1810698042]))) (.tip (readGen [0xd0e82] 11 140
  [0x3e02a8e8202062007c05a1b040409a00f80b43a08080c602101546c1010084004])))) (.fork (.fork (.fork
  (.tip (readGen [0x343aa8d84] 12 141
  [0x8205a2a04041436805f2a02f81000351a0184740be040007500fc0b45408080d402101546c1010088005, 0x0]))
  (.tip (readGen [0xd0d82] 9 136
  [0x36100824c01f015474d830205e807c04eb4360c0816002101686c101006004202a8e82686c102004400d,
  0x20b1807c05a2a3a0c082ac01f013aa8d830209a807c0551d040412a6805f1b02f810004a00420275a2a,
  0xf80aa6874181060003e02d0e82020beb40308e818408002f8021013aa8d83]))) (.fork (.tip (readGen
  [0xd152a3a74d86] 3 128
  [0x2101546c101046003e02a8e82686c1020421a0184a80be3a05f03000511b03080800028004])) (.tip
  (readGen [0xa8e9d68d0d86] 10 138
  [0x880210168a81010109a0184a80c23a0611b0308200007403c02a9a1d060401701100b4546c1810048016,
  0x8405a2a0474d820405b00840551b040406600f80aa68741810170042027551b060404801100b45408080,
  0x2d15023a6c102049c03e02d150202091008805a2a040411600f809d546c181030404202a8e820206000,
  0x7805a2a3a0c083040210168a810105d803e02a9a1d060417400f809d3608082ce0220168a810104ac03e,
  0x1a01846c0c204001a301080aa3a0808344d00bc5405e02000c480])))) (.fork (.fork (.tip (readGen
  [0x2a68d0e84] 8 135
  [0x686c101054804202d15023a6c102047403e02d0e8202055007c05a2a04040973a0611b030810000f4005, 0x2101]))
  (.tip (readGen [0xd0e82] 7 134
  [0x5474101039c04602a8e82686c102037803e02a8e9b06040a900f80aa36080809c021016874101004c009,
  0xf809d3608082dad00c63606102000b1007c05a1b040413900f80b454080824801f01]))) (.tip (readGen
  [0x3454a8e84] 12 141
  [0xda02101686c101038c04402a8e8202064807c0551b040407c00f00aa3a08080e4022015474101008800a,
  0xf80aa36080833801f01546c101065004202d0d820207c00880551b04040f101080b43608081]))))) (.fork (.fork
  (.fork (.fork (.tip (readGen [0xa8e82] 10 138
  [0x8405a1d04040b500f80aa687418102c404202d150202052808405a1b04040645405f1b03081000048009,
  0x3e0275a1b060418201080b43608082ec02101686c10105cc03e02d0d820209100])) (.tip (readGen
  [0x343a74d84] 8 135
  [0x3605e0100055807c05a1b0404097010809d686c181018803e02d0e9b060401900e809d686c181005000e,
  0x4a403e0274d8202090807c05a1d360c0823a02101547410102ec03e02a8d8202059808405a1b04040ae,
  0x4202d0e9b060416f00f80aa3a6c1810580e817c6c0be040013201080aa3a6c181]))) (.fork (.tip
  (readGen [0x343a74d84] 2 127
  [0xe8184040020e021015474101028404202a8d8202049808405a1b040409200f80b43a6c1810038005])) (.tip
  (readGen [0x7552a68d0d86] 13 142
  [0x687418101fc0440274d820203a008804e9b040405200f00b45408e9b040802a00f009d686c181009400c,
  0x8ed00c43a0620200098808805a1d04a8d820407e807c05a1d04040e501080b43a0951b04080e401100aa,
  0xf80aa68741810675a017c740c23606203000c9007c04eb4360c082])))) (.fork (.fork (.tip (readGen
  [0x343aa8d84] 10 137
  [0x36080816201f0154d0d830204c807c0551b040409801080b45408e9b0408064680612a03081000140009,
  0x474d82020c4b40308e817c080027e0210154d0d830209bb40308d81840951b04040c1680611b030812a,
  0x1a0184a80c2])) (.tip (readGen [0xd0e9d54a8d86] 11 140
  [0x5a01f01546c101026804102d0d8202035807e04e9b040406501040aa360808092020813a6c1010114009,
  0x20813a6c101067c0410274d8202086808205a1b04040b701040aa3608081]))) (.tip (readGen [0xd0e82]
  17 148 [0xf80b45408080b602101687410100d4002])))) (.fork (.fork (.fork (.tip (readGen
  [0xd0e82] 16 146 [0x1d02f8d8184080006801f01687410100cc002])) (.tip (readGen
  [0x7552a68d0d86] 14 144
  [0x2101687410106bc03e02d0e82020ca807c05a1d040408101080b4540808060021013a6c1010098005]))) (.fork
  (.tip (readGen [0xd0e82] 11 140
  [0x6e02081686c10102b40410274d820204d807c05a1b040409a01040aa3a08080d001f015474101012c007,
  0x7c0551d04040c401040b45408081])) (.tip (readGen [0x7552a68d0d86] 17 148
  [0x21013a6c101016c001])))) (.fork (.fork (.tip (readGen [0x343aa8d84] 12 141
  [0x8404e9b040407c5405e1b02f010001d404202d15020203980880551b04040725405e1d03101000090006,
  0x420274d82020ca00])) (.tip (readGen [0xa8e9d68d0d86] 9 136
  [0x7c08002ac01f013a6c101054d5017c6c0c20474d8202093007c0551b04040a45405f1b03081000070006,
  0x3e02d1502020b92a0308d81]))) (.tip (readGen [0xa8e9d68d0d86] 13 142
  [0x2096007c05a2a04040f300fc0aa3608081e4d00c2540621d0308d818810000fe020813a6c1010154006,
  0x1080b4547418104c403e02a8e82])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [0x3454a8e84] 3 129 [0x3e02a8d8202082007c05a1b04040a200f80aa3a080802001f01686c1010028004]))
  (.tip (readGen [0xd0e9d54a8d86] 4 130
  [0x2d150202085008805a1d360c080ba0220154d0d8302026008405a2a040403a012009d546c181002c006,
  0x1e013a6c10105c0042]))) (.fork (.tip (readGen [0x3454a8e84] 16 147
  [0x7c05a1b040408d00f80b454080811602101547410100d0003])) (.tip (readGen [0xa8e9d68d0d86] 11
  140 [0x3e01f8168a810105ec03e0274d82020a0007e0551d040409b00fc09d3608080de0208168a81010114007,
  0x7c05a2a04041a500fc0b45408083])))) (.fork (.fork (.tip (readGen [0x343a74d84] 12 141
  [0x7805a2a360c081a801f01686c101031c04402d151b060407500f00aa3a08080d202101686c1010088006,
  0x3e0274d82020c800])) (.tip (readGen [0xd0e9d54a8d86] 12 140
  [0x399d0308d818408000d4740be3605f02000299d02f0d817809a2a040402400f809d686c181007c016,
  0x68a8101035004202a9a1b06040c600f00b45408e9b040807c3a05c1b02e01345408080ea740c23606102,
  0x8805a2a0474d8204078807804eb4360c081dc021013aa8d8302076808404eaa360c081c6740c83606402,
  0x3605f02000a5b40310d81780800294740bc3605e02000a1aa0308e817c0800284021013aa8d830207c00,
  0x1e0168a811d3608103320220168a811d36081032c021016874d83020c880840551d360c08320a80c2]))) (.tip
  (readGen [0xd0e82] 13 142
  [0x7c0551d360c080fca80c23a061020003b008405a2a040407400fc0aa3608080aa0210168a8101014800e,
  0x686c10203f404202a8e82686c10203e804202a8e820207c807c0551d360c081aa01f015474d830203f80,
  0x8405a2a0474d82040c9007e0551b040414c00f80b4546c181051c03e02d15023a6c10204c403e02a8e82, 0x0]))))
  (.fork (.fork (.fork (.tip (readGen [0x2a68d0e84] 16 147
  [0x1080b43a080811601f0168a810100d0002])) (.tip (readGen [0x2a3ad0d84] 9 137
  [0xf80b436080821e02101547410102fc03c0274d820205a0078055343a0c0803602101686c101004400f,
  0x68a8101055803e0274d82020a8008804e9b040414f00f80b45408e9b040813e01080b45408e9b0408126,
  0x1080b45408083420220168a8101063403e02d1502020c6008405a2a040418a00f809d3608082ca02101]))) (.fork
  (.tip (readGen [0xa8e9d68d0d86] 8 136
  [0x3c01f0168a8101058003e0274d820209e807c04e9b040411500f80b45408081c0021013a6c101013c006,
  0x1080b45408083])) (.tip (readGen [0xd0d82] 14 144
  [0x7c04e9b04040a000f80b45474181022004202a8e820203d80820551d040407a00f809d546c18100a000b,
  0x1040aa3a080833601e015474d830207e008405a2a3a0c081ee021013a6c10103600420274d820206680,
  0x8405a1d04041aa])))) (.fork (.fork (.tip (readGen [0xd152a3a74d86] 13 142 [])) (.tip
  (readGen [0x343a74d84] 6 133 [0x7c0551b040416b010809d3608082b402101686c10100f0003])))
  (.tip (readGen [0xa8e82] 9 136
  [0x60740be3605f02686c101010c03e02a8e820200c3402f0e81780951d0404015680611b0308100004400c,
  0xf80b43a6c18104d403e02d0d82020953402f8e817c080021e740c23605f0200075007c055343a0c081,
  0x8404eb4360c0830201f013ad0d83020c0007c05a1d0404146]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [0x1d68d0d84] 9 137
  [0x687410102fc03e02d0e820203000840551d040401c680611d0308d81880c0003601f013a6c1010068007,
  0x7c05a1d040417c00f80b43a080825001f01])) (.tip (readGen [0x2a3ad0d84] 5 131
  [0x68a8101057404202a8e82020ac007c05a1b040411b680611d0308d81880c0023401f013a6c10100e4007,
  0x15017c6c0be0400178010809d3608082d401f01]))) (.fork (.tip (readGen [0x343a74d84] 11 139
  [0xca021015474134360810096a80be3a05f9b02fc180012404102a8e9b060404501080b4546c1810084013,
  0x7c05a1d360c08138a80c23605f020004d007e05a2a360c080e20208168a8d8302037807e0551d360c080,
  0x3a09a1b04080e101040b4546c181034803f02a8e8202061aa0304e8182080015ad00c25405f020004f00,
  0x3a6c181069403e02a8e9b060419f00fc0aa36080829202101546c101050403f02a8e9b060410d01040aa, 0xf80aa]))
  (.tip (readGen [0xa8e9d68d0d86] 13 142
  [0x8405a2a040419a01080aa3a080825801f0154d0d830207e80820551b04040f25405f1b02f810001fc006,
  0x3f02a8e82020d400])))) (.fork (.fork (.tip (readGen [0xd0e9d54a8d86] 16 146
  [0x2101686c1010168001])) (.tip (readGen [0x1d68d0d84] 6 133
  [0x840551d040415e01080b43a08082b4021013a6c10100f0003]))) (.tip (readGen [0xd0e82] 15 144
  [0x740c23605f020006d808405a1d04040da6805f1b02f810000c4003])))) (.fork (.fork (.fork (.tip
  (readGen [0xd0e9d54a8d86] 6 132
  [0x60012000f009d686c181047003e0275a1b060410e011009d546c181037403e02d15023a6c10202a000b,
  0x2d15023a6c102057803c0274d82020ad808c0551d360c082b4d00be360610200091aa02f8e81846c0c4,
  0x3e02d15023a6c10205e5a0188a80bc3a0631b031820005ac044])) (.tip (readGen [0x343a74d84] 8 135
  [0x7c05a1b040414501080aa36080827401f013a6c1010484003]))) (.tip (readGen [0x3454a8e84] 9
  137 [0x8405a2a04040ea01080b436080817a01f01547410102c003e02d151b060404300f00aa68741810054009,
  0x4202a8d82020c680840551b040415600f80aa3a6c181049803e02a8e820208980]))) (.fork (.fork (.tip
  (readGen [0x2a3ad0d84] 14 143
  [0x8404eaa360c0819c021013aa8d83020669b03100800219501846c0c6040008101080aa686c1810200008,
  0xe817c6c0be04001af680611b0308100065403e02a8d820208080])) (.tip (readGen [0xa8e9d68d0d86] 7
  134 [0x360c0822401f0154d0d830206f3402f8e818408001520210168a811d360810080021013a6c10100fc008,
  0x3e027551b060416201080b45408082be01f0168a8d830208f007c04eaa]))) (.tip (readGen
  [0x3454a8e84] 14 143
  [0xe801f01547413436081019cd00c2540621d0308180020004202a8e9b060405800f809d546c18100c000a,
  0x4040ff540611d03081343608081f8d00be36061020007d9d0308d81840951b04040f700f80b45408081,
  0x210168a8d83020ca807c05a2a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen
  [] 1 127 [0x8405a1b040409500f80b43a080801001f0154741010018003])) (.tip (readGen
  [0x3454a8e84] 5 131
  [0x54741343608102d201f0168a8101046da017c6c0be040010600f80aa36080814e01f01547410100ec005,
  0x2101]))) (.fork (.tip (readGen [0x3454a8e84] 15 145
  [0x1f01686c1010231501846c0be040008901080b454080810e02101547410100c4004])) (.tip (readGen
  [0x7552a68d0d86] 12 140
  [0x6580420275a1b060414301080b45408e9b04080c701080b45408e9b040802200f80b43a6c181007c007,
  0x5405e1b0310100068004402a9a1d060419900f80aa6874181])))) (.fork (.fork (.tip (readGen
  [0x2a3ad0d84] 12 141
  [0x474d820403a807c04e9b040407300f809d3608080d40220168a811d36081004801e01686c101007c00d,
  0x404191010809d36080828601f01546c10103e003c02d15023a6c102035004202d15020203e008805a2a,
  0x1100b43a080834c022016874101068004202d1502020ca007c05a1d])) (.tip (readGen [0xd0e82] 9 136
  [0x2d151b060413301080b43a6c18104a0e81846c0c204000b001080aa3608080a201f016874101006000b,
  0x360810302021013a6c10105f403e02d0e9b060417c00f80b454080828cd00be3a06102546c10104f8042,
  0x840551d360c083100210168a811d]))) (.tip (readGen [0xd152a3a74d86] 13 142
  [0x4000fa01080b4546c181035404202d151b060407e00f80aa3a6c18101dc03e02a8e82686c10201d8005,
  0x1a017c740c2])))) (.fork (.fork (.fork (.tip (readGen [0xd0e9d54a8d86] 14 144
  [0x21013a6c101021803e02a8d82020159d02f8d8184080005002101686c1010098004])) (.tip (readGen
  [0x2a68d0e84] 9 137
  [0x8405a1d040410f01080b45408081600210168a8101013404202d0e9b060404301100b454741810054009,
  0x3e0274d82020c0807c05534360c0827c02101686c10104d403e02d0d820209980]))) (.fork (.tip
  (readGen [0x3454a8e84] 11 139
  [0x40404a01040aa3a09a1b040804901040b4546c181011403e02a8e9b060402101080b4546c181007801b,
  0x40006800f80b43608080ce01f0168a8d83020328084055343a0c080c6a80c23605f020002580820551d,
  0x7e0551d04040b200fc0aa3a09a1b04080ad01080aa3a09a1b040809e01040aa3a6c18101c55017e6c0c1,
  0x82740c104000e101040aa3a6c1810349a0184a80c204000c401040b436080818601f8168a8e830205b80,
  0x2d151b060417700f80aa3a6c181055004202a8e9b060414001040aa3a080827002081686c1010389501,
  0x1040b4546c1810694041027551b06041a401040b4546c181067c042])) (.tip (readGen [0x2a3ad0d84] 12
  141 [0x274d8202039807c04e9b040406a00f00aa3608080d20220168a811d36081004801f01686c101007c010,
  0x546c10103e1a0178740c404000e600f00b45408e9b04080d401100aa36080818a0210168a810101f003e,
  0x68a8101066403e02d1502020cb008405a2a040419400f80b43a08083220220168a811d3608102aa01f01,
  0x1100b43a080834c02201])))) (.fork (.fork (.tip (readGen [0x2a3ad0d84] 12 141
  [0x2d1502020cc808405a2a040419600f00b45408e9b0408155010809d36080828601f01686c101007c006,
  0x22016874101068003c])) (.tip (readGen [0xd0e9d54a8d86] 10 138
  [0x546c101011c03c0274d8202022007c04e9b040404200f80b45408e9b040801d00f009d686c1810048015,
  0x2060808404eaa360c0817ca80be3a05f1b02f018002d803e02a8d8202056007c05534360c0809001f01,
  0x40416600f009d360808256a80bc3a0620200093808404e9b040412200f009d36080822c0210154d0d83,
  0x360810312022016874d83020c1007c04e9b040417600f809d3608082ea01f015474d83020ba008405a1b,
  0x1f0168a811d3608103460220168a811d]))) (.tip (readGen [0x2a3ad0d84] 14 143
  [0x201a0184740c2040007b00f809d54d0d84020163402f8d817c08e9b0404028011009d686c1810098010,
  0xee02201686c10103d1a01786c0bc040008600f00aa686c1810215a01786c0bc040008100e00aa686c181,
  0x900210154d0e8302096808805a1b04040ff6805e1b02f012a3608081f8a80c43a0641b02f01b45408081,
  0x680621d031010006bda0170740bc3605e03000ca808404eb4360c082]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [] 10 139
  [0x4202d0d82020ba008405a1d04040b101080b436080802e0210154741010048004])) (.tip (readGen
  [0x343aa8d84] 9 137
  [0x68a8101053c03e02d15020209ab40308e817c080024c01f01546c10102c003e02d0e82546c1020054007,
  0x8404e9b040418d01080b45408082c602101]))) (.fork (.tip (readGen [0xd0d82] 2 128
  [0x8404e9b040410701080aa3a080812c01f0168741010038003])) (.tip (readGen [0x2a3ad0d84] 15 145
  [0x7c05a1d04041b001080b436080810e02101686c1010208003])))) (.fork (.fork (.tip (readGen
  [0x343aa8d84] 14 143
  [0x4040ca00f00aa686c181028004402d15023a6c102020403e02d151b06040786805e1b02f0100016000d,
  0xf8021013aa8d830207daa02e8d817408e9b04040f701100aa3608081b20220154d0d830206700780551b,
  0x3c02d15023a6c10206bd501846c0c2040014e00f80aa3a6c18104b403e02755343610081])) (.tip (readGen
  [0x343aa8d84] 13 143 [0x7c04e9b040419700f80b454080828801f01546c1010320003]))) (.tip
  (readGen [0xa8e9d68d0d86] 14 144
  [0x360c081f8a80c43a062020007baa0308d817c080011001f8168a810101e803e02d15023a6c10200a0008,
  0x1080b454080835a02081547410104b404202a8d8202081008405534])))) (.fork (.fork (.fork (.tip
  (readGen [] 18 149 [])) (.tip (readGen [0xd0e9d54a8d86] 10 138
  [0x27551b06040be5405f1b02f810002d803e02a8d8202056007c04e9b040404400f80aa3a6c181005c00a,
  0x2a8e9b060417401080b436080826c01f013a6c10104ad5017c6c0be040012701080aa686c1810304042, 0x3e])))
  (.tip (readGen [0x2a68d0e84] 11 139
  [0x68a8101012804102d151b060404900f40b43a6c181011403e02a9a1b060402100f00b43a6c1810078020,
  0x7e08000d60208154d0e8302034007e05a1d360c080ca01f0168a8e8302031807c055343a0c0809601f81,
  0x3c0210168a811d36081013601e0168a8d830204d008205534360c080e201f8154d0d83020379d02fcd81,
  0x6040c468060aa0304e817e6c0bf08000b701040b45408081640208168a8d8302056807c05a2a360c081,
  0x209c008204e9b040411700fc0b43a6c181043403f02a9a1d06040e100fc0aa686c181034803e02a9a1d,
  0x20c2808204e9b040418401080b43a6c18105ec04202d0e9b060417701080aa686c181055003f02d1502,
  0x4302d0e9b06041a500fc0b45408e9b04081a4010c0b43a6c181067c0410274d82]))) (.fork (.fork (.tip
  (readGen [0x343aa8d84] 13 143
  [0x10809d3608081aa021013a6c10101f803e02d15020203b807c0551b04040765405f1d0308100009c005])) (.tip
  (readGen [0x2a3ad0d84] 11 139
  [0x820551d04d0d82040319d02fcd817e080008a01f0168a811d360810042d00c23a05f1b02f0180007800a,
  0x6805faa0304e81826c0c1080017b00fc0aa3608081c4020813aa8d8302056807e05a2a0474d820403780,
  0x1a017e740c23606083000d2b402fce81846c0c1060019f]))) (.tip (readGen [0x3454a8e84] 15 145
  [0x5408081ec01f0154741343608101a001f015474101032c03c02a8e9b060405600f009d546c18100b8007,
  0x210168a8d83020d73403095018c6c0c406000fe01080b4])))))) (.fork (.fork (.fork (.fork (.fork (.tip
  (readGen [0x7552a68d0d86] 3 128
  [0x2a9a1d06041046805f2a02f8e817c0c0006cd00c23a0611b0308180003c04202d0e82546c1020028007,
  0x8405a1d040411800f809d686c181042403e02d15023a6c1020420042])) (.tip (readGen [0x2a3ad0d84]
  12 141 [0x474d820403a808404e9b0404073011009d3608080d402201546c10101a403c02d15023a6c102009000f,
  0x207c007805a1b04040ef5405e1b02f0100039804802d15023a6c102035003e02d15020203e007005a2a,
  0x6874101068003e02d1502020ca008405a1d040419101080aa3a080832001e013a6c101050c04202a8d82, 0x1e01])))
  (.fork (.tip (readGen [0xd152a3a74d86] 17 148 [])) (.tip (readGen [0xa8e9d68d0d86]
  10 138 [0x36080817401f0168a811d36081016c021013aa8d8302058807c05a2a040404400f80b4546c181004800c,
  0x308180062404402d151d060418201080aa3a08082fc0210154d0e83020ba007c05a2a040412b00f80aa,
  0xd00be3a06102000d1aa0308e8184080031cd00c2540621d])))) (.fork (.fork (.tip (readGen
  [0xd0e82] 10 138
  [0xf809d3608082fc0210168a810104d8e817c6c0be04000b100f80aa3608080a00210168741010058007,
  0x3e02a8e9b060418900f80b45408e9b0408182])) (.tip (readGen [0xd0e9d54a8d86] 14 144
  [0x546c101036003e02d15023a6c10202200410274d820203d008405a1b04040785405f1d030810000a0008,
  0x1f013a6c10106b403f02d0d82020a4007c04eaa360c081f802101]))) (.tip (readGen [0x343a74d84] 15
  145 [0x1a0184a80c204000d001080b4546c181015804202d0e9b060402e5405f1d030810000b4004])))) (.fork
  (.fork (.fork (.tip (readGen [0x343a74d84] 16 147
  [0x840551d040408d01080b436080806801f013a6c10100bc003])) (.tip (readGen [0x1d68d0d84] 15 145
  [0x275a1b06040d000e009d546c1810159a017ca80ba3a05c1b02f020000b803e02d15023a6c10200a4009,
  0x2d151d06041ae01080b4547418104c003c02d0e820209780900551d360c081fc022013a6c101036c03c, 0x48])))
  (.fork (.tip (readGen [0x343a74d84] 12 141
  [0xcc02101686c101031c04402d0d8202038007c0551b040406a00f00aa3a08080d202101686c1010088008,
  0xf00b4546c181055404202a8d82020a180880551d360c081])) (.tip (readGen [0x2a3ad0d84] 15 145
  [0x2f8100022804202a9a1b060408901080aa687418100b8042027551b060402d010809d686c18100a400b,
  0x30810004c004202d0d8202080008405534360c081fc02101686c10103d803e027551b06040d0680611d,
  0x6805f2a02f8e817c6c0be08001ae6805f1d])))) (.fork (.fork (.tip (readGen [0x2a68d0e84] 15 145
  [0x687418103f803c02d0e820207b008805a2a04040cb01080b45408e9b040802e3a0611b030810000a4008,
  0x7805a1d360c0835c01e013a6c10106b003e02d0e9b060413000f00aa])) (.tip (readGen [0x1d68d0d84] 8
  135 [0x6874d8302031008405a1d040405f010809d546c181013da017c740be040001900e00b43a6c1810050011,
  0x547418104a5a017c740be040011d00f80b4547418103800420274d8202057007c04eb4360c0815602101,
  0x8808002de01d0168a8e83020b0008404e9b040414500f809d546c18104f003c0275a1b060413201080b4,
  0x21015474101061c04202d1502020bfb40310e81]))) (.tip (readGen [0xd152a3a74d86] 13 142
  [0x360c081aa022015474101027c03c02d151b060407f01080b4546c18101f803e02a8e82686c10201d800b,
  0x9010001fad00be3605f020007d00880551b04040f301080b43608081e4d00c2360610200072008405a2a,
  0x7c05a2a360c0833ad00bc540641d0310d81]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0xa8e9d68d0d86] 11 140 [0x7c0551b04040c4010809d36080804201f0168a81010078003])) (.tip
  (readGen [0x1d68d0d84] 9 137
  [0x840551d040415600f80b43a080825001f013a6c101044da01846c0c2040001b01080b43a6c1810054006,
  0x3e02d0e82020be00]))) (.fork (.tip (readGen [0x343a74d84] 10 137
  [0x686c101026003e02d151b060406e01080aa3a6c181019003e02d151b060402000f809d686c1810058011,
  0x3a05f1b02f812a36080816c740c23606102686c10102c403e02a8e82020533402f8d817c080013201f01,
  0x5d9501846c0c20474d82020ba2a02f8d8184080026ea80bc02d0d82020609d02f8d817c0951d04040be,
  0x7c05a2a3a6c201068c04202d151d3610083120210154d0e9b080418200f80aa3a6c181])) (.tip (readGen
  [0xa8e9d68d0d86] 14 144
  [0x6805f2a02c8e81746c0b608000f700f00aa3608081ea01f0168a810101ec04202d15023a6c10200a0009,
  0x3e02d1502020d6808404e9b040414e00f80aa3a080825a01d0154d0d830207e00840551b04040fb])))) (.fork
  (.fork (.tip (readGen [0x7552a68d0d86] 5 132
  [0x8405a2a040415900f80b43a080823401f013a6c10100e0003])) (.tip (readGen [0xa8e9d68d0d86] 6
  132 [0x68a8d830208e008404eaa360c082200210154d0d830206eaa02f8d817c080015001f013a6c10100f800c,
  0x604161540611d02f8100057803e02d1502020ad8084055343a0c082b40210168a811d36081024001f01,
  0x5405f1d030810005e404202d15023a6c10205ac03e027551b]))) (.tip (readGen [0xd152a3a74d86] 7
  134 [0x686c102058803e02a8e820209c808405a1b04040e701080aa3608081bed00bc540611d03081800378005,
  0x4202a8e82])))) (.fork (.fork (.fork (.tip (readGen [0x2a68d0e84] 9 137
  [0x8405a1b040414f01080b454080822601f016874101043c003])) (.tip (readGen [0x343aa8d84] 9 137
  [0x53d5017c6c0be040013e540611b0308100049804202d15023a6c102010c04202d0e82546c1020054008,
  0x3e0274d82020c6807c04e9b040418801080b45408082c60210168a8101]))) (.tip (readGen
  [0xd152a3a74d86] 10 138
  [0x36081016202101547413436081009002101546c1010110042027551b060401701080aa686c181004800b,
  0x20ba00840551d360c0824e01f015474134360810182d00c25405f1d02f8d817c100017c021015474134,
  0x3e02d151b060418e00f80aa3608082ea021013aa8d83]))) (.fork (.fork (.tip (readGen
  [0x3454a8e84] 14 143
  [0x3d003e02a8e820206c80840551d04d0d8204066b402f8d817c080010ad00c4540611d0308180020000b,
  0x7c05a1b04041013606201686c10103f15017c6c0c204000fb680611b030812a3608081ee01f0168a8101,
  0x8405a2a360c0832aa80be36061020008100])) (.tip (readGen [0x1d68d0d84] 10 137
  [0x6041376805f1b02f811d360808182021013ad0d830204c808404e9b040409800f80b454741810190008,
  0x210168a8101060d5017c740c2040017e010809d546c18104fc03e0275a1b]))) (.tip (readGen
  [0xd152a3a74d86] 14 144
  [0x2f8d817c08001f801f0168a8d830207b807c0551d04040ce00f80aa36080810201f01686c1010200005,
  0x34])))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0x2a68d0e84]
  2 127 [0x1080b43608081260210168a810102480420274d82020069b0308080001c004])) (.tip (readGen
  [0xd152a3a74d86] 16 146
  [0x687412a3608103626c0c4020008d01080aa686c181022c04202a8e9b060405700f809d546c18100bc005,
  0x1f01]))) (.fork (.tip (readGen [0xa8e82] 17 148
  [0x1080b43a08080b601f01547410100d4002])) (.tip (readGen [0x7552a68d0d86] 11 138
  [0x686c181050404102d15023a6c10202c950184740be3605e0368a8101027003f02d15023a6c1020128007,
  0x4102a9a1d06041983a05f9b030410006155017e6c0c10400184010809d])))) (.fork (.fork (.tip
  (readGen [0x2a3ad0d84] 10 139
  [0xe801f013a6c101054403e0274d8202093807804e9b04040b600f80aa3a080802e02101686c1010048008,
  0x3e02d1502020d1807c05a2a040418e00f80aa3a08082])) (.tip (readGen [0xd0e9d54a8d86] 13 142
  [0x54d0d830206b807805534360c08190d00c436062020003b808805534360c080ec02101686c101014800c,
  0x2f0d8178080029ad00bc540611d02f8d8178100028ea80bc3a06202000a2007804eb4360c081e002201,
  0x210168a811d36081033a01e0168a811d36081032e023016874d83020c934]))) (.tip (readGen
  [0xd152a3a74d86] 12 140
  [0x1d403e02a8e9b060407300f00aa3a09a1b040807200f80aa3a6c18101a804402a8e82686c102008800b,
  0x84740be04000f800f00b45474d840206a1d02f0d8188080018a01f0168a8d830203e008805a2a3a6c201,
  0x3e02d151b060419401080aa3a6c181050da01])))) (.fork (.fork (.fork (.tip (readGen
  [0x7552a68d0d86] 13 142
  [0x687418101fc03c0274d820203a007804e9b040405201080b45408e9b040802a010809d686c181009400b,
  0x3ad0d83020a3b402f95017c740be360610400098808405a1d04a8d820407e808405a1d04040f300f00aa,
  0x3e02d0e82020c99d02f0d8178080032402201])) (.tip (readGen [0xd0e9d54a8d86] 7 134
  [0x37c03c027551b06040de01080b454080809cd00be5405e1d02e8d8178100008001e0168a810100fc00d,
  0x40415c01080b4540808276021013a6c101047c03e02d15020208a008c05534360c0822401f013a6c101,
  0x8804e9b040418601080aa686c18105880380274d82020af807c04e9b]))) (.fork (.tip (readGen
  [0x2a3ad0d84] 5 131
  [0x3402f008005e003e0274d82020b500840551d040415800f80b436080823601f0168a8101029c005])) (.tip
  (readGen [0xa8e9d68d0d86] 11 140
  [0x3e01f8168a810105ec03f02d150202086807e0551d040409b01040aa3608080d00208168a81010114008,
  0x3d02d1502020d2807e0551d04041a400f80b45408083])))) (.fork (.fork (.tip (readGen [] 12 141
  [0xf80b43a0808044021015474101007c002])) (.tip (readGen [0xd0e9d54a8d86] 10 138
  [0x7c080016c01f0154d0d8302058807c0551b04040ac00f80b45408e9b040801d00f009d686c181004800c,
  0x40417501080b45408082ced00c23606102000a8aa02f8e8184080024e01f013aa8d830205f340309501,
  0x1f0168a811d360810346021016874d83020c1007c04e9b]))) (.tip (readGen [0xd152a3a74d86] 13 142
  [0x8408001c801f0168a8d830206a80780551d040409f00f80b4546c18101f804202a8e82686c10201d800c,
  0x3a6c181051da01846c0c204000fa01100b43608081f201f01686c10103c803e02a8d8202072b402f9501,
  0x780551b040419300f80b43a0951b040819201080aa]))))) (.fork (.fork (.fork (.fork (.tip
  (readGen [] 8 135
  [0x7c740be360620300031008405a1b040405f00f809d686c1810065a017ca80c23a0611b02e8200005000d,
  0x547410103a403e02a8e82686c102038004202d0e8202057007c05a1d360c0815602101547410102a9501,
  0xf80aa3a09a1b040816000f80aa6874181049403e02d0d8202090807c04eb4360c0823a02101])) (.tip
  (readGen [0xd0e82] 10 138
  [0x840551d04040ba680611d030810002c403e02d0d8202056007c05a1d040401601080b454741810048006,
  0x4202a8d82020b380]))) (.fork (.tip (readGen [0xd0e9d54a8d86] 3 128
  [0x474d8204082008404eaa360c0814401f0168a8101025003e02d0e9b060400f00f809d546c1810028008,
  0x1f013a6c1010460e818404002120210154d0d8302084007c05a2a])) (.tip (readGen [0x2a3ad0d84] 14
  143 [0x308100021804202a9a1b0604085680611b0308100020404202a9a1b060408000f809d686c181009800c,
  0xf00b43608081fed00c23606102546c10103f1501846c0c204d15020207b807c05a1b04040f4680611b,
  0xd00be3a05f02000d7b4031950184740c23606104000ca807c0551d040412e])))) (.fork (.fork (.tip
  (readGen [0xd0e9d54a8d86] 13 142
  [0x11009d3608081e6021013aa8d830207200880551b040409f01080b45408080aa01f01686c101015000a,
  0x5408e9b040819d00f80b43a6c1810648e81846c0c2040014701100b43a6c18104c404c027551b06040fd, 0xf80b4]))
  (.tip (readGen [0x343aa8d84] 10 137
  [0xdc01f0154d0e9b080405c3a0611b030812a360808090d00c2360610200010008404eb4546c2010048012,
  0x54d0d840205f1d0308d818409a2a04040b601080aa686c181026404202a8d820204c340308e817c08000,
  0x2f8d817c08002ce0210168a811d36081022cd00c23a05f02546c101030404202a8e9b06040c0010809d,
  0x6805f2a02f811d36080831201f0168a8e9b080418201080b45408e9b040817600f80aa6874d84020ba1d,
  0x680612a0308d81880ce9b04041a3]))) (.tip (readGen [0xd0e82] 13 142
  [0xf80aa3a08080fa0210168a810101d003f02d15020202a008205a2a04040526805f1b02f810000a800e,
  0x1080aa3a08081f2740be36061020006b807c05a1b04040d600f80aa3a6c181035403e02a8e9b060407e,
  0x8405a2a0474d8204098807c04e9b040412c00f80aa3a09a1b04080fd01080aa3a09a1b04080fa])))) (.fork (.fork
  (.fork (.tip (readGen [] 17 147 [0x6805f1b030810000d4001])) (.tip (readGen
  [0xd0e9d54a8d86] 10 138 [0x8405a1b040413600f809d36080825601f0168a81010140003]))) (.tip
  (readGen [0xd0e9d54a8d86] 9 136
  [0x40801c00f80aa6874d840200d807c05534360c08034024015475a1b0804015011009d686c1810044024,
  0x2a9a1b060404d01080aa686c1810119a01846c0c20474d8202021807c04e9b040404100f80b45408e9b,
  0x205f808804eaa360c0817a022013aa8d830205e3402f8e81786c0ba06000b401100aa686c18102c0042,
  0x8404e9b040412a01080aa3a6c18104a1501846c0c204d150202093007c05534360c08226022015474d83,
  0x5195017c740be3605e0368a810104f9a0188a80be3a0611b031020004d5a0178740be3605d030009980,
  0x68a811d3608102ac0210168a8101054da017c740be3605e03000a81d0310d8188080029e02101686c101,
  0x3a6c181060404202a8e9b060417c00f809d3608082e4a80c23605f02000b2aa0308d818408002c602201,
  0x5408e9b040818d00f80b45408e9b040818c01080b45408e9b040818a00f80b45408e9b040818800f80b4,
  0x1080b45408e9b04081a101080b4]))) (.fork (.fork (.tip (readGen [0xd0e9d54a8d86] 13 142
  [0xfca80bc3a05e1b02e018001dc03c02d0d820203a1d02f0d817809a2a04040275405e1d03101000094014,
  0x6040e400e00b45408e9b04080d501100aa3608081980220168a811d36081010801e0168a811d3608100,
  0xa2007805a1d360c08262024013aa8d830207d008804eb4360c081e0021013a6c101039403e027551b,
  0x8805a2a0474d82040cb807c05a1d360c08324740c43606202000a69d0308d8184080028e740bc3605e02,
  0x1e015474d83020d4807c05a2a0474d82040ce80])) (.tip (readGen [0x2a3ad0d84] 11 139
  [0x96020813aa8d8302024aa0304d817e080008a01f0168a811d360810042a80c23a05f1b0310180007801b,
  0x5408e9b040806f01040aa686c18101a004202a8d820203380860551d04d0d8204031807c05534360c080,
  0xfc0b45408e9b04080d200fc09d546c18102b4044027551b060409e01040b45408e9b040807100fc0b4,
  0x52403e0274d82020a0807e05a1d040411701040b436080821802081546c101038803f02a9a1b06040e1,
  0x6874101061403f02d0e82020c22a02fce818208002f6d00be5405f1d02f8d817c10002ee020813a6c101,
  0x1d0308d8184080034a0208154d0e83020d22a02fce81826c0c2060019f01040aa3a080831e01f81]))) (.tip
  (readGen [0x2a3ad0d84] 14 143
  [0x7c080035e01f01547410104b804202d0d820207a008c04eaa360c0819ca80c43a0611b03181800204005,
  0x2a0308d81])))))) (.fork (.fork (.fork (.fork (.fork (.tip (readGen [0xd152a3a74d86] 5 132
  [0x840551b040417801080aa3a08082d201f01686c1010418003])) (.tip (readGen [0x343aa8d84] 6
  133 [0x420274d82020bc807c04e9b040415e01080b45408082460210168a81010480004]))) (.fork (.tip
  (readGen [0xa8e82] 17 148 [0x2101547410100d4001])) (.tip (readGen [0xa8e9d68d0d86]
  9 136 [0x2f0e81746c0be06a8e820200d808404eaa360c0803401d01687551b080401501100b4546c181004401c,
  0x546c18102bc03e02a8d8202052007c055343a0c080c0a80bc3605e0268a8101010c04202d150202020b4,
  0x43c04402d151b06040ea01080aa687418102fc04402a9a1b06040bd00f80b45408e9b04080b400f809d,
  0x36081026a01f0168a810104a804202a9a1d06041286805f2a02f0d817c0ce9b040412600f80b4546c181,
  0x40b1b40309501886c0c2060015600f80b45408e9b04081506805f2a02f811d36080827c0210168a811d,
  0x5405e1d02f8180063003c02d151d060418000f80aa3a08082fa0210154d0e83020be007805a2a0474d82,
  0x150184740c204001a1680622a0328e81840c0031ad00be])))) (.fork (.fork (.tip (readGen
  [0x3454a8e84] 12 141
  [0x780551d360c081a801f015474101031c03e02a8e9b060407500f80aa3a08080e00210168a8101007c008,
  0x4202a8e9b060415500f80b45408081de01d0168a8d830207300])) (.tip (readGen [0xd0e9d54a8d86] 13
  142 [0x40807e011009d3608080f2740b83605c020003b9d02e0d817009a2a04040275405e1b02f0100009401a,
  0x68a811d3608101aa0220154d0d830206400880551b040409f01100b45408e9b040808400e00b45408e9b,
  0x274d8202079809004eb4360c081e0022013a6c101039403e027551b06040e401100aa3608081ac01801,
  0xa3aa0310e81706c0bc060014400f00b43a6c18104c403c027551b06040fd012009d546c18103e803c,
  0x3a6c101064c03c02d0e9b06041925405e1d0320d81880c0029a01f0168a810105315017c740c43606103,
  0x780551d360c0835201e0168a811d36081033a0240168a811d36081032e02201]))) (.tip (readGen
  [0xd0e82] 16 146
  [0x1f0168a811d36081036201f0168741010371501846c0be04000d101080b45474181020c004])))) (.fork (.fork
  (.fork (.tip (readGen [0x343a74d84] 15 145
  [0x2101547410102300420274d8202019008405a1b04040313a0611b02f810000b4004])) (.tip (readGen
  [0x2a3ad0d84] 11 139
  [0x40006501040aa3a09a1b040806300f80aa686c181012d50182740bf04000456805f1d02f81000078011,
  0xfc09d686c18102dc03f02d15023a6c10201bc03f0275a1b060406b01040aa686c18101a150182740bf,
  0x6805faa02fce81826c0bf080017b00f00b45408e9b04081406805f9d02fc100043403e02a9a1b06040c4,
  0x5405f1d0304d817e100034a01f8154d0e83020d23402fd5017e740c13605f84000cf808205a1d0404185,
  0xd00be]))) (.fork (.tip (readGen [0x343a74d84] 9 137
  [0x8405a1b040411301080aa3a080817a02101686c10102c003e02d0e9b060401b00f809d686c1810054009,
  0x3e02a8d82020b180840551b0404135010809d36080825001f0168a8d830209300])) (.tip (readGen
  [0x7552a68d0d86] 15 144
  [0xf00b43a6c181020803e02755343610080ac0210168a811d360810062740be3605f0268a810100b8008,
  0x3095017c740c23606104000d83402f8e8184080035801f013ad151b08040d000f80b45408e9b04080cf, 0x34]))))
  (.fork (.fork (.tip (readGen [0x2a68d0e84] 12 141
  [0x8805a1d04040ef01100aa686c181035004202d150202063807805534360c080ea01f0168a81010088006,
  0x380274d82020d300])) (.tip (readGen [0xd0e9d54a8d86] 7 134
  [0x360c0822401f013aa8d830206f007c05a2a0474d8204054aa02f8d8184080008001f0168a810100fc008,
  0x4202a9a1b0604162010809d3608082be01f013ad0d830208f008405534]))) (.tip (readGen
  [0xa8e9d68d0d86] 9 136
  [0x7c0551d040417d00f80b4540808254d00be5405f0200076007c04e9b040405101080b4546c1810044006,
  0x1f0168a8e83020c000]))))) (.fork (.fork (.fork (.fork (.tip (readGen [0x1d68d0d84] 10 139
  [0x7c04e9b04040c101080aa3a080803a01f016874101005c003])) (.tip (readGen [0xa8e82] 6 132
  [0xf80aa68741810441a0188a80c23a0611b0310200043803e02d151b06040dd01080aa686c18102a000b,
  0xc202101686c101056c04202a8e82686c102056804202d0e9b0604123680612a0308e81846c0c2080011c,
  0x1f0154741343608102d801e016874d83020b58084055343a0c082]))) (.fork (.tip (readGen
  [0x1d68d0d84] 12 141
  [0x7804eaa360c081a801f013a6c101031c03c027551b060407500f009d3608080e0021013a6c1010088008,
  0x3c02d1502020d3008804eaa360c082aa01c0168a8e830207300])) (.tip (readGen [0x2a3ad0d84] 15 145
  [0x2a8e8202097809005534360c081fc02201686c10103d803e02a9a1d060402e00f809d686c18100a4008,
  0xd00c43a06202000d7008805a1d04041ac680611d030810004c003c])))) (.fork (.fork (.tip (readGen
  [0x2a68d0e84] 18 149 [])) (.tip (readGen [0x2a3ad0d84] 7 133
  [0x7c6c0be04d150202054807c04eb4360c080c201f0168a811d36081009ca80be36061023a6c101010000e,
  0x480210168a811d360810228740c236061020006f9d0308d81840951b04040de00f80aa686c18102e0e81,
  0x2755343610082c4a80be3a06302000afb402f8d817c08002b801f013aa8d830209c807c04eb4360c082,
  0x540611d02f81000618042]))) (.tip (readGen [0xd0e82] 16 146
  [0x7c05a1d04040dc6805f1b02f810000d0002])))) (.fork (.fork (.fork (.tip (readGen [0xd0e82] 6
  132 [0x38d00c2540611d0308d8184100022001f0168a8e8302087007c0551d360c0815001f01546c10100f800a,
  0x20b5b402f95017c740be3605f04000b0807805a1d360c082b401f0168a8d8302091807c05a2a3a0c082,
  0x8405a1d360c082d80210168a8d83])) (.tip (readGen [0x343aa8d84] 8 135
  [0x3608101c00210168a810102cc04202a9a1b06040ab00f80b43a0951b04080626805f1b0308100013c011,
  0x1080b45408e9b040812900f80b4546c181049550184740be0400115010809d3608081d601f0168a811d,
  0x2d15023a6c102058004202d1502020a92a02f8d817c080027aa80c236061020009e007c05a2a0404134,
  0x3e0274d82020c5807c04e9b0404187680611b02f8100059003e]))) (.tip (readGen [0xd152a3a74d86] 9
  136 [0x36080808601f01546c101010404202d0eaa361008036022013aa9a1b080401500f80aa686c1810044018,
  0x6805f2a0308e81846c0c208000bc00f80aa3a09a1b04080af01080aa3a09a1b0408046680611b030812a,
  0x3a09a1b040811301080aa686c181043c03e02a9a1b06040ea010809d546c18102fda017c6c0c204000bd,
  0x20b1807c0551d360c0826a01f015474d8302099808404eaa360c082500210168a8e9b080412600f80aa,
  0x63003e02d151b0604188010809d546c18105f003e02a8d82020b900840551d360c082ca022015474d83,
  0x3c02d151b060418d01080b4546c181]))) (.fork (.fork (.tip (readGen [0x2a3ad0d84] 15 145
  [0x308180022803e02a9a1b060408900f80aa687418100b803c027551b060402d00f009d686c18100a400b,
  0x9800880551d040412f00e00aa686c18103f803c02d0d820207b008804eaa360c081a0d00be3a0621b,
  0x3a0621b031010006b9a0184a80be3a05e03])) (.tip (readGen [0x2a3ad0d84] 12 141
  [0x274d8202039808804e9b040406a01100aa3608080d201e0168a811d36081004801f01686c101007c011,
  0x8000e601200b45408e9b04080d400f00aa36080818a01f0168a810101f004402d15023a6c10201d4042,
  0x6874101064403c02d15023a6c102055403e0274d82020a180840551b04040f8680662a0310e81786c0bc,
  0x3c02d1502020cc808405a2a040419600f80b454080832802101]))) (.tip (readGen [0x3454a8e84] 15
  145 [0x840c001fc0210168a810103d803e02a8e82686c102034003e02a8e9b060405600f809d546c18100b8007,
  0x1f0168a8d83020d7008405a2a0404100680612a0310e81]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.tip (readGen [0x2a68d0e84] 3 129
  [0x4202d0d8202084808404e9b040403601080b454080802001f013a6c101003c004])) (.tip (readGen
  [0x343a74d84] 3 129 [0x3e02a8d820208480840551d04040a200f80b43608080200210154741010028004])))
  (.fork (.tip (readGen [0xa8e82] 16 146 [0x340308d817c080011602101547410100cc002])) (.tip
  (readGen [0xa8e9d68d0d86] 9 136
  [0x2028aa0308d818409a2a040404300f80b454080808202201687551b080401500f80b4546c1810044019,
  0x76007c05a2a360c081d401e0154d0d830205e80840551b04040a401080aa6874181018003e0274d82,
  0x3608102660210154d0e83020943403115018808e9b040412601080b4546c181043da017ca80bc3605f03,
  0x40015601080b45408e9b0408150680612a030811d36080827c01f0168a811d36081026a0210168a811d,
  0x680612a0308100062004202d151d060418001080aa687418105f004402d15023a6c102058da0178a80bc,
  0x3402f9501786c0be060018d680612a03081000631a01846c0be040018a])))) (.fork (.fork (.tip
  (readGen [0x343a74d84] 11 139
  [0x2a8e8202033808205a1b040404a3a0609b02fc100012404102a8e9b060404501080b4546c181008400d,
  0x3a6c18105ec04202d151b060414001040b4546c181034803f02d151b060407101040b4546c18101bc03e,
  0x7c0551d360c0834a01f815474d83020cf807e04e9b040418f00fc0aa])) (.tip (readGen
  [0xd0e9d54a8d86] 14 144
  [0x7c04eaa360c081f801e01546c10102800420274d820203d807c05a1b04040783a05f1b02f810000a0008,
  0x10809d36080835a0210168a8101053804202d0d82020a400]))) (.tip (readGen [0xd0e82] 13 142
  [0x9001f015474d830203f007805a2a360c080eed00bc5405d1d0308d818810000ec01f0168a8101014800d,
  0x407d008805a2a3a0c081e0d00bc5405e1d02f0d817810001ae021015474d830206ab40310e818808001,
  0x6874d83020d4806c05a2a0474d82040c9008805a2a360c0829a0210168a8d83020a3807c0551d04d0d82,
  0x2201])))) (.fork (.fork (.fork (.tip (readGen [0x343aa8d84] 14 145
  [0x8404e9b040408800f80aa3608080580210168a810100a0003])) (.tip (readGen [0xd0e9d54a8d86] 11
  140 [0x3e020813a6c10105ec0410274d8202086808205a1b040406b01040aa36080809201f813a6c1010114007,
  0x8604e9b04041a5010809d3608083]))) (.fork (.tip (readGen [0xa8e9d68d0d86] 6 132
  [0x3aa8d8302088007c05a2a360c0821c0210154d0d830206eb402f8e81840800150021013a6c10100f800a,
  0x2f810005e4042027551b060416100f80b45408082b60220154d0e83020ad007c05a2a360c0823801f01,
  0x6805f2a])) (.tip (readGen [0xd0d82] 13 142
  [0x547418101f803c02a8e820203c809004eaa360c080ee026013ad151b0804027011009d546c181009401b,
  0x5474181035403c0274d8202066007804eb4360c0819001e013a6c101027c03c02d151d060408401300b4,
  0x6040fa00d00aa3a09a1b04080f000f00aa3a08081ca021015474d8302072007804e9b04040d601600b4,
  0x53403a027551b0604147012009d546c181051004402a9a1d060413100e00aa3a6c18103f403802a8e9b,
  0x67404402a8e82020cd006805a2a3a0c0832e01e015474101064c04802a9a1d060419200e009d546c181,
  0x150190740cc3605e03000d4807c05a1d04041a801200b45474181])))) (.fork (.fork (.tip (readGen
  [0xd152a3a74d86] 12 140
  [0x60406a5405f1b030810001a404102a8e9b060405300f80b43a0951b040802301080aa686c181007c012,
  0x5405f9b02fc100038c03e02d151d3610081a8a80c2360610200062808405a2a3a6c20101d404102a8e9b,
  0x27551b060419001080aa3a6c181052804102a8e9b060414300f80b4546c18103c55017e6c0bf04000ed,
  0x1040b4546c181067004402d151b060419900f80b4546c181065803f02d0e82546c102064403e])) (.tip
  (readGen [0x343aa8d84] 11 139
  [0x1040b43a0951b040806301040b45408e9b0408045680611b0308100008404202d15023a6c102007800b,
  0x68a811d3608102f601f81546c10102c803f02a9a1b06040ad00fc0aa3a6c181026da0182740bf040006f,
  0x1f0168a811d36081034a01f0168a811d36081033e01f81]))) (.tip (readGen [0x3454a8e84] 8 135
  [0x2a8d8202075808405a2a04040e9680611b030810003a003e02a8e9b060404f01080aa68741810050007,
  0x1f015474101051403e02a8e82686c10204c803e]))))) (.fork (.fork (.fork (.fork (.tip (readGen
  [0xd0d82] 11 140 [0x8404e9b040409a01080b43608080c601f0154741010078003])) (.tip (readGen
  [0x7552a68d0d86] 12 140
  [0xd401d013ad0d8302029b40310e81906c0c4060002300f00b45408e9b040802200e00b43a6c181007c018,
  0x3a6c102032403e02a9a1d060407c00f009d54d0d840203a808805a2a0474d8204039007c04eb4360c080,
  0x6874d8302077008405a1d04a8d8204076808405a1d04a8d8204071808804eaa686c201035003c02d1502,
  0x360c0829601c013ad0d83020a5007c04eb4360c0828601f013ad0d83020a10090055343a0c081e201e01,
  0x20cc8088055343a0c0832c0210154d0e83020ca1d0318d818408003220220168a8e83020c8007c04eb4,
  0x7c05a2a3a0c0834e01e0154d0e83]))) (.fork (.tip (readGen [0xd0e82] 9 136
  [0x3e02a8d82020a9807c0551d04040a400f80b436080813a01f0168741010060004])) (.tip (readGen
  [0xa8e9d68d0d86] 14 144
  [0x8205a2a040419b00fc0aa3a080825a01f0154d0d830207e2a02f0d817808001ee01f01546c10103d4006,
  0x4202a8e82020d500])))) (.fork (.fork (.tip (readGen [0xd0e9d54a8d86] 17 148
  [0x2101686c101016c001])) (.tip (readGen [0x1d68d0d84] 5 131
  [0x840551d040415d680611d0308100056403e02d0e82020ac007c05a2a3a0c0823401f013a6c10100ec006,
  0x1f013ad0d83020b480]))) (.tip (readGen [0xd0e82] 14 144
  [0x840551d040410201100aa3a6c18103dc04202d0d820206c008405a2a04040786805f1b02f810000b0007,
  0x1f8168a810105200410274d820209680])))) (.fork (.fork (.fork (.tip (readGen [0x2a68d0e84] 5
  131 [0x3a080823601f0154d0d8302085807c05a2a040403b00f80b4360808072d00be3a05f1b02f018000e0008,
  0x2101686c10105a804202d151b060416901080b45408e9b040815900f80b4])) (.tip (readGen
  [0x343a74d84] 11 139
  [0x5474d8302032807e05a1b040404a00fc0aa3a6c181011403e02d151b060402100f80aa3a6c1810078012,
  0x4040b25405f1b02f8100027803e02d0e9b060409c01040aa3a09a1b040806800f80aa3a08080ce01f81,
  0x20a0807e05a1b040413800fc0aa3a6c181043404102a8e820207100840551d04d0d8204062008205a1b,
  0x21015474d83020bb808405a2a360c082a801f81546c101052404202a8d82]))) (.tip (readGen
  [0x2a68d0e84] 12 141
  [0x7805534360c081a801f0168a8101031c04402a9a1b060407500f00b45408080e00210168a81010088007,
  0x11009d36080834c0220154d0d83020aa80]))) (.fork (.fork (.tip (readGen [0xd0e9d54a8d86] 14
  144 [0x546c18103f004202a8d8202066807c05a2a0474d8204044008405a1b04040785405f1b02f810000a0006,
  0x7c04e9b04041ad00f809d])) (.tip (readGen [0x2a3ad0d84] 12 141
  [0xe201f81546c10103b403f02a8d8202071808204e9b040405300f80b43a080804602101686c101007c009,
  0x208168a8101067003f02d0e82020c8808404e9b040414a00f80b45408081]))) (.tip (readGen
  [0xa8e9d68d0d86] 15 146
  [0x3e02d1502020d7007c0551b04040fe010809d3608080ac02101547410100b8004])))))) (.fork (.fork (.fork
  (.fork (.fork (.tip (readGen [0x7552a68d0d86] 4 130
  [0x5405f1d0308d81880c000ba0210168a811d36081009801f013a6c10100dc04202d0e82546c102002c006,
  0x4202d1502020ab808405a1d0404119])) (.tip (readGen [0xa8e82] 10 138
  [0x6c0210154d0e8302058808405534360c0803a01f0154741010059a0184a80c23a0611b0308200004800b,
  0x1201f013ad0d83020c1008405a1b040417501080b4546c18102f804202d15020205d008405a1d360c081,
  0x210154d0d83020d1807c05534360c083]))) (.fork (.tip (readGen [0x2a3ad0d84] 2 127
  [0x7c0551b04040a16805f010004b007c04e9b040409301080b454080812001f0168741010034005])) (.tip
  (readGen [0xd0d82] 12 140
  [0x2035007c04eaa360c080a601e013ad151b0804024011009d686c181008803e02a8e82686c102007c018,
  0xf00aa3a6c181031403c02d151d060407c00f009d68a8d840203a807804eb4360c080e401f013aa8d83,
  0x5474d8302071808804eb4546c201035003c0275a1b06040d300f009d686c18103240420275a1b06040c6,
  0xc8007804eaa360c0829401f013aa8d83020a180780551d04d0d820407700840551d360c081da02101,
  0x3a0c083320220168a8e83020cb007805a2a3a0c083280220154d0e83020c8b402f950188740c43605f04,
  0xd00c23606102000d3807005a2a])))) (.fork (.fork (.tip (readGen [0x343aa8d84] 9 137
  [0x3a6c1010621a0184740be040013e00f80b454080826a01f01546c10102c003e02d0e82546c1020054005, 0x1f01]))
  (.tip (readGen [0xd0e9d54a8d86] 10 138
  [0x360c0817c740c236061020005b00840551b04040ac01080b45408e9b040801d010809d686c181004800a,
  0x40d1807c05a2a0474d82040c4807c05a1d360c08304021013a6c10105d403e02d1502020b3808404eaa,
  0x8405a2a0474d82]))) (.tip (readGen [0xd0e82] 16 146
  [0x1a01846c0be04000d100f80b45408080b402101687410100cc003])))) (.fork (.fork (.fork (.tip
  (readGen [0xd0d82] 17 148 [0x2101686c10100d4001])) (.tip (readGen [0xd0d82] 16 146
  [0x1f0154d0e83020d8807c05a1b04040dc00f809d686c1810344003]))) (.fork (.tip (readGen
  [0xd0e82] 10 138
  [0x846c0c208000b100f80aa3a080814a021016874d830202e00840551b040402001080b45474181004800c,
  0x680611b02f810003040420274d820206000840551d04d0d820405f007c05a2a04040b5680612a0308e81,
  0x4202d15023a6c102060804202d0d820209b807c0551d04040c2])) (.tip (readGen [0x2a3ad0d84] 15 145
  [0xf80b43a0808360021013a6c1010164002])))) (.fork (.fork (.tip (readGen [0x343aa8d84] 12
  141 [0x5408e9b04080e6540621b03101000351a0178740c4040007501100aa3608080e001f01546c1010088009,
  0x7804e9b0404199010809d36080832c740bc3605e02000aa807c05a2a040414301100b4])) (.tip (readGen
  [0x1d68d0d84] 9 137
  [0x10809d546c18104f803e02d0e8202094007c0551d04040ec010809d360808160021013a6c1010134008,
  0x21015474101062004202d1502020c0807c05a1d040417c]))) (.tip (readGen [0xa8e82] 13 142
  [0x360c081aa01f0154d0e8302064007805534360c080fc0210154d0e830203b007c055343a6c201009c009,
  0x1f0154741343608103520220168a8d830207d2a02f8e817c08001e00210154d0e830206b807805534]))))) (.fork
  (.fork (.fork (.fork (.tip (readGen [0xa8e82] 13 142
  [0x68a8d830207d008405534360c081aa0210154d0d830203f007c055343a0c080ec01f0168741010148007,
  0x1f013ad0d83020c9008405a1d360c0828e01f01])) (.tip (readGen [0x2a3ad0d84] 8 135
  [0xf80aa3a09a1b040806200f00b45408e9b040804f011009d686c18100f404402a8e82686c1020050016,
  0x7c05a2a04040eb01080b43608081d2d00bc3a05d1b02e8180038003e02a8d820205d808c04e9b04040b3,
  0x7804e9b0404134010809d546c18104c950184740c2040012900e009d686c181049404202a8e820209080,
  0x1080aa687418105bc04202d15023a6c1020591a0178a80be3a05d1b02e020005800440274d82020a900,
  0x2a02f8e817c080033c0210168a8101061c04202d0e82020bf808405a2a0404171]))) (.fork (.tip
  (readGen [0x343a74d84] 14 143
  [0x5cd00c23606102547410103f004202d151d3610081ee02101686c101032804202a8e82686c1020200005,
  0x10809d3608082])) (.tip (readGen [0x2a3ad0d84] 12 141
  [0x2a8d8202062808805a2a0474d820403a807c04e9b040406a01100aa3608080d202101686c101007c00b,
  0x40419901080b454080832c01e0168a811d3608102aa022013a6c101050c03c02d15023a6c102035003c,
  0x4402d0e82020d0007805a2a])))) (.fork (.fork (.tip (readGen [0xd0d82] 9 136
  [0x7c0551d04041723a05f1b030810002fc0420274d820204eb402f8d818408000c002101686c1010060005, 0x0]))
  (.tip (readGen [0x2a3ad0d84] 8 135
  [0x4081153a0611b0308100038004202a9a1b06040b901080b45408e9b040804f010809d686c18100f4009,
  0x5405f1d030810005e9a01846c0c2040016000f809d546c18104c80420275a1b060412500f80b45408e9b]))) (.tip
  (readGen [0x2a3ad0d84] 8 135
  [0x686c181049403e02a8e8202090808405a2a04040eb00f80b43608081d2d00c43a05f1b02f81800380009,
  0x1f0154d0e83020b7aa0308d817c08002c0021013a6c10104e8044027551b060413200f809d])))) (.fork (.fork
  (.fork (.tip (readGen [0x343aa8d84] 8 135
  [0x3a6c1020380042027551b06040b900f80aa686c18102ada0184a80c2040004f01080b4546c18100f400d,
  0x4c804202d151b060412500f80aa3a6c1810475a017ca80be040011500f809d546c18103a004202d1502,
  0x1080b45408e9b040817a01080aa3a6c18105bd50184740c2040013d00f80aa686c181])) (.tip (readGen
  [0x343aa8d84] 11 139
  [0xa000840551d360c081380208168a811d3608100ca01f81687412a3608100c602081546c1010128008,
  0x1f813a6c10106615017c740c2040015400f80b4540808282a80c23a05f02]))) (.tip (readGen [0xd0d82]
  10 138 [0x3a6c101026404202a8e82020321d02f8d817c080002e01f01686c101005804202a8e82686c102004800f,
  0x2a8e8202091008404eb4360c0818202101687410103000420275a1b06040b100f809d36080815801f01,
  0x1080aa3a08082ec01f01547410105d4e817c6c0be040017401080aa3a08082e6021013a6c10104dc03e]))) (.fork
  (.fork (.tip (readGen [0xa8e9d68d0d86] 14 144
  [0x4202d15020204080840551b0404080010809d3608080b001f01547410100c0004])) (.tip (readGen
  [0x7552a68d0d86] 9 136
  [0x540621d03101345408080360220168a811d36081003401f0168a8e9b080401500e80b43a6c1810044022,
  0x3a0c080c001f0168a811d36081009a01f0168a811d36081008c021016874101010404202a9a1d060401c,
  0x687412a360810178023013ad0d830205a007c05a2a0474d8204058007805a2a0474d8204057807c05a2a,
  0x20878084055343a0c081d801e016874d8302075007c05a2a3a0c0817e01f01687412a36081017a01f01,
  0xf009d686c18104d40420275a1b060413300f00b4547418104a003e027553436100824c021016874d83,
  0x3ad0d83020b2807c055343a0c082ac022013ad0d83020a8007804eb4360c0829e022013aa9a1b080413e,
  0x6874181062950184740c204001815405f1b0308100060003e02d151d060417c01080b43a08082e402101,
  0xf80aa6874181068403e02a9a1d060418d00f00aa]))) (.tip (readGen [0xa8e82] 15 144
  [0xd00be36061020008000840551d04040da540611b0308100021c003]))))))))))

end KnightMoveScan

end Knot
